module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pairings on Tor

This file constructs the pairing on the canonical `A`-module models for
`Tor^R_n(M, A)`.  The chain-level augmentation from the tensor of two degree-zero
single complexes to the single complex on `M ⊗[R] N` is explicit.  Its derived
comparison is then combined with scalar extension and the cohomology product.

@stack 068J
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ModuleCat
open ModuleCat.MonoidalCategory
open scoped DerivedTensorProduct TensorProduct

universe u

-- Local instance justification (instance diamond): select the standard derived-category model
-- only for the Tor pairing construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat.Tor.Pairing

section SingleComplex

variable {R : Type u} [CommRing R]

local notation "singleC" =>
  CochainComplex.singleFunctor (ModuleCat R) (0 : ℤ)
local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

/-- The degreewise augmentation from the tensor of two degree-zero single complexes to the
single complex on the ordinary tensor product. -/
@[stacks 068J "degreewise single-complex tensor augmentation"]
noncomputable def singleTensorComponent (M N : ModuleCat R) (j : ℤ) :
    (HomologicalComplex.tensorObj
      (Functor.obj singleC M) (Functor.obj singleC N)).X j ⟶
      (Functor.obj singleC (ModuleCat.of R ((↑M) ⊗[R] ↑N))).X j :=
  HomologicalComplex.mapBifunctorDesc fun p q h ↦
    if hp : p = 0 then
      if hq : q = 0 then
        let hj : j = 0 :=
          h.symm.trans ((congrArg₂ (· + ·) hp hq).trans (zero_add 0))
        ((HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 M p hp).hom ⊗ₘ
            (HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 N q hq).hom) ≫
          (HomologicalComplex.singleObjXIsoOfEq
            (ComplexShape.up ℤ) 0
            (ModuleCat.of R ((↑M) ⊗[R] ↑N)) j hj).inv
      else 0
    else 0

/-- The degreewise single-complex tensor augmentation commutes with the differentials. -/
@[stacks 068J "single-complex tensor augmentation commutes with differentials"]
theorem singleTensorComponent_comm
    (M N : ModuleCat R) (i j : ℤ) (h : (ComplexShape.up ℤ).Rel i j) :
    singleTensorComponent M N i ≫
        (Functor.obj singleC (ModuleCat.of R ((↑M) ⊗[R] ↑N))).d i j =
      (HomologicalComplex.tensorObj
          (Functor.obj singleC M) (Functor.obj singleC N)).d i j ≫
        singleTensorComponent M N j := sorry

/-- The canonical augmentation from the tensor of two degree-zero single complexes to the
degree-zero single complex on their ordinary tensor product. -/
@[stacks 068J "single-complex tensor augmentation"]
noncomputable def singleTensorComplexMap (M N : ModuleCat R) :
    HomologicalComplex.tensorObj
        (Functor.obj singleC M) (Functor.obj singleC N) ⟶
      Functor.obj singleC (ModuleCat.of R ((↑M) ⊗[R] ↑N)) :=
  HomologicalComplex.Hom.mk (singleTensorComponent M N)
    (singleTensorComponent_comm M N)

/-- The canonical derived tensor augmentation for two modules placed in degree zero. -/
@[stacks 068J "derived single-object tensor augmentation"]
noncomputable def singleTensorComparison (M N : ModuleCat R) :
    DerivedCategory.DerivedTensor.Bifunctor.obj
        (Functor.obj singleD M) (Functor.obj singleD N) ⟶
      Functor.obj singleD (ModuleCat.of R ((↑M) ⊗[R] ↑N)) :=
  let SM := Functor.obj singleC M
  let SN := Functor.obj singleC N
  DerivedCategory.DerivedTensor.Bifunctor.functor.map
      (Prod.mkHom
        ((DerivedCategory.singleFunctorIsoCompQ
          (ModuleCat R) (0 : ℤ)).hom.app M)
        ((DerivedCategory.singleFunctorIsoCompQ
          (ModuleCat R) (0 : ℤ)).hom.app N)) ≫
    DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ SM SN ≫
    (DerivedCategory.Q : CochainComplex (ModuleCat R) ℤ ⥤
      DerivedCategory (ModuleCat R)).map (singleTensorComplexMap M N) ≫
    (DerivedCategory.singleFunctorIsoCompQ
      (ModuleCat R) (0 : ℤ)).inv.app
      (ModuleCat.of R ((↑M) ⊗[R] ↑N))

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero component of the augmentation sends a pure tensor to itself. -/
theorem singleTensorComplexMap_zero (M N : ModuleCat R) :
    HomologicalComplex.ιTensorObj (Functor.obj singleC M) (Functor.obj singleC N) 0 0 0 (by simp) ≫
        (singleTensorComplexMap M N).f 0 ≫
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (ModuleCat.of R ((↑M) ⊗[R] ↑N)) 0 rfl).hom =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M 0 rfl).hom ⊗ₘ
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 N 0 rfl).hom := by
  dsimp only [singleTensorComplexMap, singleTensorComponent, HomologicalComplex.ιTensorObj]
  rw [← Category.assoc, HomologicalComplex.ι_mapBifunctorDesc]
  simp

/-- The canonical comparison is natural in each of its two module arguments. -/
theorem singleTensorComparison_naturality
    {M M' N N' : ModuleCat R} (f : M ⟶ M') (g : N ⟶ N') :
    DerivedCategory.DerivedTensor.Bifunctor.functor.map
        (Prod.mkHom (Functor.map singleD f) (Functor.map singleD g)) ≫
      singleTensorComparison M' N' =
    singleTensorComparison M N ≫ Functor.map singleD (f ⊗ₘ g) := sorry

/-- Right exactness of tensor: the specified comparison identifies H⁰ of the derived tensor
with H⁰ of the ordinary tensor placed in degree zero. Together with
`singleTensorComplexMap_zero`, this is the canonical H⁰ identification, sending `[m ⊗ n]`
to `m ⊗ n`. This does not assert invertibility in any other degree. -/
theorem singleTensorComparison_homology_zero_isIso (M N : ModuleCat R) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) 0).map
      (singleTensorComparison M N)) := sorry

end SingleComplex

section ScalarExtension

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

/-- The comparison from the fixed-right derived tensor of two scalar-extended degree-zero
objects to the scalar extension of their ordinary tensor product. -/
@[stacks 068J "scalar-extended tensor target comparison"]
noncomputable def scalarExtensionTensorComparison (M N : ModuleCat R) :
    let E := ModuleCat.DerivedExtension.Tensor.extension (algebraMap R A)
    DerivedCategory.DerivedTensor.Right.obj
        (E.obj (Functor.obj singleD M)) (E.obj (Functor.obj singleD N)) ⟶
      E.obj (Functor.obj singleD (ModuleCat.of R ((↑M) ⊗[R] ↑N))) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.extension (algebraMap R A)
  let XM := E.obj M0
  let XN := E.obj N0
  let rightToBifunctor :
      DerivedCategory.DerivedTensor.Right.obj XM XN ⟶
        DerivedCategory.DerivedTensor.Bifunctor.obj XM XN :=
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp XN XM).hom
  let scalarComparison :
      DerivedCategory.DerivedTensor.Bifunctor.obj XM XN ⟶
        E.obj (DerivedCategory.DerivedTensor.Bifunctor.obj M0 N0) :=
    ((ModuleCat.DerivedExtension.Tensor.nativeComparisonIso
      (algebraMap R A)).app (M0, N0)).inv
  rightToBifunctor ≫ scalarComparison ≫ E.map (singleTensorComparison M N)

/-- The scalar-extension tensor comparison built from an explicitly supplied left-derived
witness.  The middle factor is the inverse of the aligned comparison for that very witness;
the two outside factors are the canonical fixed-right/bifunctor identifications and the
derived image of the single-complex augmentation. -/
@[stacks 068J "witness-aware scalar-extended tensor comparison"]
noncomputable def scalarExtensionTensorComparisonOf
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) :
    let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
      (algebraMap R A) hasLeftDerived
    E.obj (Functor.obj singleD M) ⊗[A]^L E.obj (Functor.obj singleD N) ⟶
      E.obj (Functor.obj singleD (ModuleCat.of R ((↑M) ⊗[R] ↑N))) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
    (algebraMap R A) hasLeftDerived
  let rightToBifunctor :
      DerivedCategory.DerivedTensor.Right.obj (E.obj M0) (E.obj N0) ⟶
        DerivedCategory.DerivedTensor.Bifunctor.obj (E.obj M0) (E.obj N0) :=
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp (E.obj N0) (E.obj M0)).hom
  rightToBifunctor ≫
    (ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIso
      (algebraMap R A) hasLeftDerived).inv.app (M0, N0) ≫
    E.map (singleTensorComparison M N)

/-- The witness comparison is definitionally the displayed three-factor composite. -/
theorem scalarExtensionTensorComparisonOf_eq
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) :
    scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N =
      (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp
        ((ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
          (algebraMap R A) hasLeftDerived).obj (Functor.obj singleD N))
        ((ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
          (algebraMap R A) hasLeftDerived).obj (Functor.obj singleD M))).hom ≫
      (ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIso
        (algebraMap R A) hasLeftDerived).inv.app
        (Functor.obj singleD M, Functor.obj singleD N) ≫
      (ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
        (algebraMap R A) hasLeftDerived).map (singleTensorComparison M N) := by
  rfl

/-- Compatibility with the canonical comparison, using the named aligned-comparison bridge. -/
theorem scalarExtensionTensorComparisonOf_eq_legacy
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) :
    scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N =
      scalarExtensionTensorComparison (A := A) M N := by
  unfold scalarExtensionTensorComparisonOf scalarExtensionTensorComparison
  rw [ModuleCat.DerivedExtension.Tensor.Independent.Derived.alignedComparisonIso_eq_legacy,
    ModuleCat.DerivedExtension.Tensor.nativeComparisonIso_eq]
  rfl

end ScalarExtension

section Pairing

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

local notation "Hₐ" =>
  DerivedCategory.homologyFunctor (ModuleCat A)
local notation "singleD" =>
  DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)

/-- The canonical `A`-module model for `Tor^R_n(M, A)`, obtained as degree `-n` cohomology
after derived extension of scalars. -/
@[stacks 068J "A-module model for Tor"]
noncomputable abbrev obj (M : ModuleCat R) (n : ℕ) : ModuleCat A :=
  (Hₐ (-(n : ℤ))).obj
    ((ModuleCat.DerivedExtension.Tensor.extension
      (algebraMap R A)).obj (Functor.obj singleD M))

/-- Equation 15.64.0.3 (068J): the Tor pairing constructed from an explicit derived tensor
model on `D(A)`. -/
@[stacks 068J "Tor pairing from an explicit derived tensor model"]
noncomputable def pairingOf
    [MonoidalCategory (DerivedCategory (ModuleCat A))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat A))
    (M N : ModuleCat R) (n m : ℕ) :
    (obj (A := A) M n ⊗ obj (A := A) N m : ModuleCat A) ⟶
      obj (A := A) (ModuleCat.of R ((↑M) ⊗[R] ↑N)) (n + m) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.extension (algebraMap R A)
  let XM := E.obj M0
  let XN := E.obj N0
  let degreeEq : (-(n : ℤ) + -(m : ℤ)) = -((n + m : ℕ) : ℤ) :=
    (Int.neg_add (a := (n : ℤ)) (b := (m : ℤ))).symm.trans
      (congrArg Neg.neg (Nat.cast_add n m).symm)
  derivedCohomologyProduct T (-(n : ℤ)) (-(m : ℤ)) XM XN ≫
    eqToHom
      (congrArg
        (fun i => (Hₐ i).obj (XM ⊗[A]^L XN)) degreeEq) ≫
    (Hₐ (-((n + m : ℕ) : ℤ))).map
      (scalarExtensionTensorComparison (A := A) M N)


/-- Equation 15.64.0.3 (068J): the canonical pairing
`Tor^R_n(M, A) ⊗[A] Tor^R_m(N, A) ⟶ Tor^R_{n+m}(M ⊗[R] N, A)`. -/
@[stacks 068J "canonical Tor pairing"]
noncomputable def pairing (M N : ModuleCat R) (n m : ℕ) :
    (obj (A := A) M n ⊗ obj (A := A) N m : ModuleCat A) ⟶
      obj (A := A) (ModuleCat.of R ((↑M) ⊗[R] ↑N)) (n + m) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.extension (algebraMap R A)
  kFlatDerivedCohomologyProductWith (-(n : ℤ)) (-(m : ℤ)) (E.obj M0) (E.obj N0) ≫
    eqToHom (congrArg
      (fun i => (Hₐ i).obj (E.obj M0 ⊗[A]^L E.obj N0))
      (by simp only [Nat.cast_add, neg_add])) ≫
    (Hₐ (-((n + m : ℕ) : ℤ))).map
      (scalarExtensionTensorComparison (A := A) M N)

/-- The explicit-model Tor pairing using a supplied left-derived witness for scalar extension. -/
@[stacks 068J "witness-aware Tor pairing from an explicit derived tensor model"]
noncomputable def pairingOfWitness
    [MonoidalCategory (DerivedCategory (ModuleCat A))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat A))
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    (obj (A := A) M n ⊗ obj (A := A) N m : ModuleCat A) ⟶
      obj (A := A) (ModuleCat.of R ((↑M) ⊗[R] ↑N)) (n + m) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
    (algebraMap R A) hasLeftDerived
  let XM := E.obj M0
  let XN := E.obj N0
  let degreeEq : (-(n : ℤ) + -(m : ℤ)) = -((n + m : ℕ) : ℤ) :=
    (Int.neg_add (a := (n : ℤ)) (b := (m : ℤ))).symm.trans
      (congrArg Neg.neg (Nat.cast_add n m).symm)
  derivedCohomologyProduct T (-(n : ℤ)) (-(m : ℤ)) XM XN ≫
    eqToHom
      (congrArg
        (fun i => (Hₐ i).obj (XM ⊗[A]^L XN)) degreeEq) ≫
    (Hₐ (-((n + m : ℕ) : ℤ))).map
      (scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N)

/-- Homology-map calculation for the witness-aware explicit-model pairing. -/
theorem pairingOfWitness_homology_map
    [MonoidalCategory (DerivedCategory (ModuleCat A))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat A))
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    pairingOfWitness (A := A) T hasLeftDerived M N n m =
      let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
        (algebraMap R A) hasLeftDerived
      let XM := E.obj (Functor.obj singleD M)
      let XN := E.obj (Functor.obj singleD N)
      derivedCohomologyProduct T (-(n : ℤ)) (-(m : ℤ)) XM XN ≫
        eqToHom (congrArg (fun i => (Hₐ i).obj (XM ⊗[A]^L XN))
          ((Int.neg_add (a := (n : ℤ)) (b := (m : ℤ))).symm.trans
            (congrArg Neg.neg (Nat.cast_add n m).symm))) ≫
        (Hₐ (-((n + m : ℕ) : ℤ))).map
          (scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N) := by
  rfl

/-- The native K-flat Tor pairing using the same explicit scalar-extension witness. -/
@[stacks 068J "witness-aware canonical Tor pairing"]
noncomputable def pairingWithWitness
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    (obj (A := A) M n ⊗ obj (A := A) N m : ModuleCat A) ⟶
      obj (A := A) (ModuleCat.of R ((↑M) ⊗[R] ↑N)) (n + m) :=
  let M0 := Functor.obj singleD M
  let N0 := Functor.obj singleD N
  let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
    (algebraMap R A) hasLeftDerived
  let degreeEq : (-(n : ℤ) + -(m : ℤ)) = -((n + m : ℕ) : ℤ) :=
    (Int.neg_add (a := (n : ℤ)) (b := (m : ℤ))).symm.trans
      (congrArg Neg.neg (Nat.cast_add n m).symm)
  kFlatDerivedCohomologyProductWith (-(n : ℤ)) (-(m : ℤ)) (E.obj M0) (E.obj N0) ≫
    eqToHom (congrArg
      (fun i => (Hₐ i).obj (E.obj M0 ⊗[A]^L E.obj N0)) degreeEq) ≫
    (Hₐ (-((n + m : ℕ) : ℤ))).map
      (scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N)

/-- Homology-map calculation for the witness-aware native pairing. -/
theorem pairingWithWitness_homology_map
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    pairingWithWitness (A := A) hasLeftDerived M N n m =
      let E := ModuleCat.DerivedExtension.Tensor.Independent.Derived.E
        (algebraMap R A) hasLeftDerived
      kFlatDerivedCohomologyProductWith (-(n : ℤ)) (-(m : ℤ))
        (E.obj (Functor.obj singleD M)) (E.obj (Functor.obj singleD N)) ≫
        eqToHom (congrArg
          (fun i => (Hₐ i).obj
            (E.obj (Functor.obj singleD M) ⊗[A]^L E.obj (Functor.obj singleD N)))
          ((Int.neg_add (a := (n : ℤ)) (b := (m : ℤ))).symm.trans
            (congrArg Neg.neg (Nat.cast_add n m).symm))) ≫
        (Hₐ (-((n + m : ℕ) : ℤ))).map
          (scalarExtensionTensorComparisonOf (A := A) hasLeftDerived M N) := by
  rfl

/-- The witness-aware explicit-model pairing agrees with the legacy pairing after the named
aligned-comparison compatibility bridge. -/
theorem pairingOfWitness_eq_pairingOf
    [MonoidalCategory (DerivedCategory (ModuleCat A))]
    (T : DerivedCategory.DerivedTensor.Right.Monoidal.Model (C := ModuleCat A))
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    pairingOfWitness (A := A) T hasLeftDerived M N n m = pairingOf (A := A) T M N n m := by
  unfold pairingOfWitness pairingOf
  rw [scalarExtensionTensorComparisonOf_eq_legacy]

/-- The witness-aware native pairing agrees with the legacy native pairing. -/
theorem pairingWithWitness_eq_pairing
    (hasLeftDerived :
      (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, u} (algebraMap R A))).HasLeftDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    [Small.{u} R] (M N : ModuleCat R) (n m : ℕ) :
    pairingWithWitness (A := A) hasLeftDerived M N n m = pairing (A := A) M N n m := by
  unfold pairingWithWitness pairing
  rw [scalarExtensionTensorComparisonOf_eq_legacy]

end Pairing

end CategoryTheory.ModuleCat.Tor.Pairing
