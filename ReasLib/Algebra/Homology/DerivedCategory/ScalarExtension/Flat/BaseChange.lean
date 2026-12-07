module

public import ReasLib.Algebra.Category.ModuleCat.Tor.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.BaseChangeHomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat tensor-product base change

@stack 0DJD

This leaf records the explicit ring maps and the derived-homology comparison used in
Lemma 15.61.5.  The tensor-product maps are concrete; flatness and invertibility are
separate proposition-valued statements.
-/

@[expose] public section

open CategoryTheory Algebra.TensorProduct
open scoped TensorProduct

universe u

noncomputable section

namespace CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange

variable {R R' A B A' B' : Type u}
variable [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
variable [CommRing A'] [CommRing B']
variable [Algebra R R'] [Algebra R A] [Algebra R B]
variable [Algebra R' A'] [Algebra R' B']
variable [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']
variable [IsScalarTower R R' A'] [Algebra R B'] [IsScalarTower R R' B']

/-- The source tensor-product ring in the flat base-change square. -/
@[stacks 0DJD "source ring of a flat tensor-product square"]
abbrev sourceRing : Type u := A ⊗[R] B

/-- The target tensor-product ring in the flat base-change square. -/
@[stacks 0DJD "target ring of a flat tensor-product square"]
abbrev targetRing : Type u := A' ⊗[R'] B'

/-- The intermediate left base-change ring. -/
@[stacks 0DJD "left intermediate ring in flat base change"]
abbrev leftBaseRing : Type u := A ⊗[R] R'

/-- The intermediate right base-change ring. -/
@[stacks 0DJD "right intermediate ring in flat base change"]
abbrev rightBaseRing : Type u := R' ⊗[R] B

/-- The left factor map `A → A' ⊗[R'] B'`, viewed as an `R`-algebra map. -/
@[stacks 0DJD "left factor map in flat base change"]
noncomputable def leftFactorMap : A →ₐ[R] targetRing (R' := R') (A' := A') (B' := B') :=
  ((includeLeft : A' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).restrictScalars R).comp
    (IsScalarTower.toAlgHom R A A')

/-- The right factor map `B → A' ⊗[R'] B'` induced by a map on the normalized right factor. -/
@[stacks 0DJD "right factor map in flat base change"]
noncomputable def rightFactorMap (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B') :
    B →ₐ[R] targetRing (R' := R') (A' := A') (B' := B') :=
  ((includeRight : B' →ₐ[R'] targetRing (R' := R') (A' := A') (B' := B')).restrictScalars R).comp
    ((bMap.restrictScalars R).comp
      (includeRight : B →ₐ[R] rightBaseRing (R := R) (R' := R') (B := B)))

/-- The explicit tensor-product ring map in the base-change square. -/
@[stacks 0DJD "tensor-product ring map in flat base change"]
noncomputable def productMap
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B') :
    sourceRing (R := R) (A := A) (B := B) →+*
      targetRing (R' := R') (A' := A') (B' := B') :=
  (@Algebra.TensorProduct.productMap R (targetRing (R' := R') (A' := A') (B' := B'))
      A B inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance
      (leftFactorMap (A := A) (A' := A') (B' := B'))
      (rightFactorMap (B := B) (B' := B') bMap)).toRingHom

/-- The left factor map used in the source flatness hypothesis. -/
@[stacks 0DJD "left tensor-product base-change map"]
noncomputable def leftBaseChangeMap :
    leftBaseRing (R := R) (R' := R') (A := A) →ₐ[R] A' :=
  Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom R A A')
    (IsScalarTower.toAlgHom R R' A')

/-- Flatness of the direct tensor-product map follows from the two source flatness hypotheses. -/
@[stacks 0DJD "flatness of the tensor-product base-change map"]
theorem productMap_flat_of_baseChange [Module.Flat R R']
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (haFlat :
      letI : Algebra (leftBaseRing (R := R) (R' := R') (A := A)) A' :=
        (leftBaseChangeMap (R := R) (R' := R') (A := A) (A' := A')).toAlgebra
      Module.Flat (leftBaseRing (R := R) (R' := R') (A := A)) A')
    (hbFlat :
      letI : Algebra (rightBaseRing (R := R) (R' := R') (B := B)) B' := bMap.toAlgebra
      Module.Flat (rightBaseRing (R := R) (R' := R') (B := B)) B') :
    letI : Algebra (sourceRing (R := R) (A := A) (B := B))
        (targetRing (R' := R') (A' := A') (B' := B')) :=
      (_root_.CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange.productMap
        (R := R) (R' := R') (A := A) (B := B) (A' := A') (B' := B') bMap).toAlgebra
    Module.Flat (sourceRing (R := R) (A := A) (B := B))
      (targetRing (R' := R') (A' := A') (B' := B')) := sorry

/-- The specified map on the right factor. -/
def rightRingMap
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B') : B →+* B' :=
  bMap.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

/-- Cohomology of the original derived tensor, retaining its source tensor-ring action. -/
abbrev sourceHomology (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    ModuleCat.{u} (A ⊗[R] B) :=
  DerivedBaseChange.homologyModule (R := R) (R' := B) M i

/-- Cohomology of the iterated derived tensor, with its target tensor-ring action. -/
abbrev targetHomology (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    ModuleCat.{u} (A' ⊗[R'] B') :=
  DerivedBaseChange.homologyModule (R := R') (R' := B')
    ((derivedExtensionOfScalars (algebraMap A A')).obj M) i

/-- The comparison of the actual derived tensor routes, after forgetting the left action.
It is the explicit extension counit applied to the two explicit extension units. -/
def tensorRouteComparison
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (M : DerivedCategory (ModuleCat.{u} A)) :
    (Pushout.DerivedExtension.baseDerived (R := R) (R' := B)).obj M ⟶
      (derivedRestrictionOfScalars (rightRingMap bMap)).obj
        ((Pushout.DerivedExtension.baseDerived (R := R') (R' := B')).obj
          ((derivedExtensionOfScalars (algebraMap A A')).obj M)) := by
  let X := (derivedExtensionOfScalars (algebraMap A A')).obj M
  let Y := (derivedRestrictionOfScalars (algebraMap R' A')).obj X
  let N := (derivedExtensionOfScalars (algebraMap R' B')).obj Y
  let β := (derivedRestrictionOfScalars (algebraMap R A)).map
      ((derivedExtensionUnitExplicit (algebraMap A A')).app M) ≫
    (DerivedRestriction.compObjIsoOfEq (algebraMap R A) (algebraMap A A')
      (algebraMap R A') (IsScalarTower.algebraMap_eq R A A') X).inv ≫
    (DerivedRestriction.compObjIsoOfEq (algebraMap R R') (algebraMap R' A')
      (algebraMap R A') (IsScalarTower.algebraMap_eq R R' A') X).hom ≫
    (derivedRestrictionOfScalars (algebraMap R R')).map
      ((derivedExtensionUnitExplicit (algebraMap R' B')).app Y) ≫
    (DerivedRestriction.compObjIsoOfEq (algebraMap R R') (algebraMap R' B')
      (algebraMap R B') (IsScalarTower.algebraMap_eq R R' B') N).inv ≫
    (DerivedRestriction.compObjIsoOfEq (algebraMap R B) (rightRingMap bMap)
      (algebraMap R B') (by
        ext r
        change algebraMap R B' r = bMap
          ((Algebra.TensorProduct.includeRight : B →ₐ[R] R' ⊗[R] B) (algebraMap R B r))
        rw [(Algebra.TensorProduct.includeRight : B →ₐ[R] R' ⊗[R] B).commutes]
        exact ((bMap.restrictScalars R).commutes r).symm) N).hom
  exact (derivedExtensionOfScalars (algebraMap R B)).map β ≫
    (derivedExtensionCounitExplicit (algebraMap R B)).app
      ((derivedRestrictionOfScalars (rightRingMap bMap)).obj N)

/-- The comparison on underlying cohomology. -/
def tensorRouteHomologyMap
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).map
      (tensorRouteComparison (A' := A') bMap M) ≫
    (derivedRestrictionHomologyIso (rightRingMap bMap) _ i).hom

/-- The actual route comparison intertwines the two tensor-product actions. -/
theorem tensorRouteHomologyMap_smul
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    (t : A ⊗[R] B) (m : sourceHomology (R := R) (B := B) M i) :
    tensorRouteHomologyMap (A' := A') bMap M i (t • m) =
      @SMul.smul (A' ⊗[R'] B') (targetHomology (A' := A') (R' := R') (B' := B') M i)
        inferInstance (productMap (A := A) (A' := A') bMap t)
        (tensorRouteHomologyMap (A' := A') bMap M i m) := sorry

/-- The canonical comparison from ordinary extension of the original tensor cohomology
 to cohomology of the iterated derived tensor. The transpose is an ordinary module adjunction. -/
def homologyComparison
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (ModuleCat.extendScalars (productMap (A := A) (A' := A') bMap)).obj
        (sourceHomology (R := R) (B := B) M i) ⟶
      targetHomology (A' := A') (R' := R') (B' := B') M i :=
  ((ModuleCat.extendRestrictScalarsAdj (productMap (A := A) (A' := A') bMap)).homEquiv _ _).symm
    ((ModuleCat.homEquiv
      (M := sourceHomology (R := R) (B := B) M i)
      (N := (ModuleCat.restrictScalars (productMap (A := A) (A' := A') bMap)).obj
        (targetHomology (A' := A') (R' := R') (B' := B') M i))).symm
      ({ toFun := fun m : sourceHomology (R := R) (B := B) M i ↦
           tensorRouteHomologyMap (A' := A') bMap M i m
         map_add' := (tensorRouteHomologyMap (A' := A') bMap M i).hom.map_add
         map_smul' := tensorRouteHomologyMap_smul (A' := A') bMap M i } :
        sourceHomology (R := R) (B := B) M i →ₗ[A ⊗[R] B]
          (ModuleCat.restrictScalars (productMap (A := A) (A' := A') bMap)).obj
            (targetHomology (A' := A') (R' := R') (B' := B') M i)))

/-- Stacks 0DJD: the canonical comparison between the cohomology of the two actual
 derived tensor routes is an isomorphism of target tensor-product modules. -/
@[stacks 0DJD "Lemma 15.61.5"]
theorem homologyComparison_isIso
    (bMap : rightBaseRing (R := R) (R' := R') (B := B) →ₐ[R'] B')
    (haFlat :
      letI : Algebra (leftBaseRing (R := R) (R' := R') (A := A)) A' :=
        (leftBaseChangeMap (R := R) (R' := R') (A := A) (A' := A')).toAlgebra
      Module.Flat (leftBaseRing (R := R) (R' := R') (A := A)) A')
    (hbFlat :
      letI : Algebra (rightBaseRing (R := R) (R' := R') (B := B)) B' := bMap.toAlgebra
      Module.Flat (rightBaseRing (R := R) (R' := R') (B := B)) B')
    [Module.Flat R R']
    (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    IsIso (homologyComparison (A' := A') bMap M i) := sorry

end CategoryTheory.ModuleCat.DerivedExtension.FlatBaseChange
