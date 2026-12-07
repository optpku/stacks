module

public import ReasLib.RingTheory.Extension.Cotangent.Obstruction
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Ext.Functor
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Canonical
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.ExtendScalars
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison

/-! # Derived comparisons for presentation obstruction modules -/

@[expose] public section

set_option backward.privateInPublic true
open CategoryTheory Algebra Algebra.Generators Algebra.Extension MvPolynomial
open scoped NaiveCotangent
noncomputable section
universe u
namespace Algebra.NaiveCotangent.Obstruction

/-- The degree-one map of the presentation complex associated to a relation homomorphism. -/
private def presentationDegreeOne {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    (NaiveCotangent.complex (Generators.naive (I := J)).toExtension).X 1 ⟶
      ((ModuleCat.restrictScalars φ.toRingHom).obj
      (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))) :=
  ConcreteCategory.ofHom
    ({ toFun := fun y ↦ f (NaiveCotangent.liftEquiv (Generators.naive (I := J)).toExtension y)
       map_add' := by
         intro x y
         change f (x.down + y.down) = _
         exact f.map_add _ _
       map_smul' := by
         intro r x
         change f (r • x.down) = φ r • f x.down
         exact f.map_smulₛₗ _ _ } :
      NaiveCotangent.Lift (Generators.naive (I := J)).toExtension →ₗ[MvPolynomial ι Λ ⧸ J]
        (ModuleCat.restrictScalars φ.toRingHom).obj
          (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)))

set_option backward.isDefEq.respectTransparency false in
/-- Differentials into degree one vanish after the presentation degree-one map. -/
private theorem presentationToSingle_d_comp {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : (NaiveCotangent.complex (Generators.naive (I := J)).toExtension).X 1 ⟶
      ((ModuleCat.restrictScalars φ.toRingHom).obj
      (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))))
    (i : ℕ) (hi : (ComplexShape.down ℕ).Rel i 1) :
    (NaiveCotangent.complex (Generators.naive (I := J)).toExtension).d i 1 ≫ f = 0 :=
  by
    have hi : i = 2 := hi.symm
    subst i
    have hd : (NaiveCotangent.complex (Generators.naive (I := J)).toExtension).d (1 + 1) 1 = 0 := by
      ext x
      rfl
    rw [hd]
    exact CategoryTheory.Limits.zero_comp

/-- Chain map from the presentation complex to `I[1]`, zero in degree 0. -/
private def presentationToSingle {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    NaiveCotangent.complex (Generators.naive (I := J)).toExtension ⟶
      (HomologicalComplex.single
        (ModuleCat (MvPolynomial ι Λ ⧸ J)) (ComplexShape.down ℕ) 1).obj
        (((ModuleCat.restrictScalars φ.toRingHom).obj
      (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)))) :=
  HomologicalComplex.mkHomToSingle (presentationDegreeOne π J φ f)
    (presentationToSingle_d_comp π J φ (presentationDegreeOne π J φ f))

/-- Derived morphism associated to a chain map into a degree-one single complex. -/
private def derivedFromSingle {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat R) ℕ} {N : ModuleCat R}
    (toSingle : K ⟶
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N) :
    DerivedCategory.Q.obj (K.extend ComplexShape.embeddingDownNat) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Q.map (HomologicalComplex.extendMap toSingle
      ComplexShape.embeddingDownNat) ≫
    DerivedCategory.Q.map
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
        N 1 (-1 : ℤ) rfl).hom ≫
    ((DerivedCategory.singleFunctors (ModuleCat R)).shiftIso (1 : ℤ) (-1) 0
      (add_neg_cancel (1 : ℤ))).inv.app N

private theorem derivedFromSingle_map_smul {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat R) ℕ} {N : ModuleCat R}
    (r : R) (f : K ⟶
      (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N) :
    derivedFromSingle (r • f) = r • derivedFromSingle f := by
  have hext : HomologicalComplex.extendMap (r • f) ComplexShape.embeddingDownNat =
      r • HomologicalComplex.extendMap f ComplexShape.embeddingDownNat := by
    ext i : 1
    by_cases hi : ∃ j, ComplexShape.embeddingDownNat.f j = i
    · obtain ⟨j, hj⟩ := hi
      simp [HomologicalComplex.extendMap_f _ _ hj]
    · exact (K.isZero_extend_X ComplexShape.embeddingDownNat i
        (fun j hj ↦ hi ⟨j, hj⟩)).eq_of_src _ _
  simp only [derivedFromSingle, hext, Functor.map_smul, Linear.smul_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem moduleFunctor_smul {R : Type u} [CommRing R]
    (K : DerivedCategory (ModuleCat R)) (i : ℤ) (N : ModuleCat R) (r : R)
    (f : (DerivedCategory.Ext.moduleFunctor K i).obj N) :
    (r • f : (DerivedCategory.Ext.moduleFunctor K i).obj N) =
      @SMul.smul R
        (K ⟶ ((DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj N)⟦i⟧)
        (Linear.homModule (R := R) K _).toSMul r f := by
  change (MulOpposite.unop (algebraMap R (End K)ᵐᵒᵖ r)) ≫ f = _
  rw [Algebra.algebraMap_eq_smul_one]
  change (r • 𝟙 K) ≫ f = _
  simp
  rfl

private theorem derivedFromSingle_comp {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat R) ℕ} {N : ModuleCat R}
    (f : K ⟶ L)
    (g : L ⟶ (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N) :
    derivedFromSingle (f ≫ g) =
      DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat) ≫
        derivedFromSingle g := by
  simp only [derivedFromSingle, HomologicalComplex.extendMap_comp,
    Functor.map_comp, Category.assoc]

private theorem derivedFromSingle_eq_zero_of_boundary {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat R) ℕ} {N : ModuleCat R}
    (f : K ⟶ (HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N)
    (s : K.X 0 ⟶ N)
    (hf : f.f 1 = K.d 1 0 ≫ s ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 N).inv) :
    derivedFromSingle f = 0 := by
  let h : ∀ i j, K.X i ⟶
      ((HomologicalComplex.single (ModuleCat R) (ComplexShape.down ℕ) 1).obj N).X j
    | 0, 1 => s ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 1 N).inv
    | _, _ => 0
  have hzero : ∀ i j, ¬(ComplexShape.down ℕ).Rel j i → h i j = 0 := by
    intro i j hij
    rcases i with _ | i
    · rcases j with _ | (_ | j)
      · rfl
      · exact (hij rfl).elim
      · rfl
    · rfl
  have heq : f = Homotopy.nullHomotopicMap h := by
    apply HomologicalComplex.to_single_hom_ext
    rw [hf, Homotopy.nullHomotopicMap_f
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
      (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
    simp [h]
  have ht : Homotopy f 0 := by
    rw [heq]
    exact Homotopy.nullHomotopy h hzero
  have hQ := DerivedCategory.Q_map_eq_of_homotopy (ModuleCat R)
    (ht.extend ComplexShape.embeddingDownNat)
  simp only [HomologicalComplex.extendMap_zero, Functor.map_zero] at hQ
  simp only [derivedFromSingle, hQ, CategoryTheory.Limits.zero_comp]

set_option backward.isDefEq.respectTransparency false in
private def extMapRepresentative {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom) →+
      (DerivedCategory.Ext.moduleFunctor
        (Algebra.naiveCotangentObject Λ (MvPolynomial ι Λ ⧸ J)) (1 : ℤ)).obj
        ((ModuleCat.restrictScalars φ.toRingHom).obj
          (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))) where
  toFun f := derivedFromSingle
    ((NaiveCotangent.generatorsHomotopyEquiv
      (Generators.self Λ (MvPolynomial ι Λ ⧸ J)) (Generators.naive (I := J))).hom ≫
      presentationToSingle π J φ f)
  map_zero' := by
    have h : presentationToSingle π J φ 0 = 0 := by
      apply HomologicalComplex.to_single_hom_ext
      have hd : presentationDegreeOne π J φ 0 = 0 := rfl
      simp only [presentationToSingle, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.zero_f, hd, CategoryTheory.Limits.zero_comp]
    simp [h, derivedFromSingle, CategoryTheory.Limits.comp_zero,
      CategoryTheory.Limits.zero_comp]
  map_add' := by
    intro f g
    have h : presentationToSingle π J φ (f + g) =
        presentationToSingle π J φ f + presentationToSingle π J φ g := by
      apply HomologicalComplex.to_single_hom_ext
      have hd : presentationDegreeOne π J φ (f + g) =
          presentationDegreeOne π J φ f + presentationDegreeOne π J φ g := rfl
      simp only [presentationToSingle, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.add_f_apply, hd, Preadditive.add_comp]
    simp [h, derivedFromSingle, HomologicalComplex.extendMap_add,
      Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem extMapRepresentative_well_defined {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    (LinearMap.range (homDifferential J φ
      (RingHom.SquareZeroExtension.KernelModule π.toRingHom))).toAddSubgroup ≤
      (extMapRepresentative π J φ).ker := by
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  let s : (NaiveCotangent.complex (Generators.naive (I := J)).toExtension).X 0 ⟶
      ((ModuleCat.restrictScalars φ.toRingHom).obj
        (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))) :=
    ConcreteCategory.ofHom
      ({ toFun := g.toFun, map_add' := g.map_add, map_smul' := g.map_smulₛₗ } :
        (Generators.naive (I := J)).toExtension.CotangentSpace →ₗ[MvPolynomial ι Λ ⧸ J]
          (ModuleCat.restrictScalars φ.toRingHom).obj
            (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)))
  have hz : derivedFromSingle
      (presentationToSingle π J φ (homDifferential J φ _ g)) = 0 := by
    apply derivedFromSingle_eq_zero_of_boundary _ s
    rw [presentationToSingle, HomologicalComplex.mkHomToSingle_f]
    rfl
  change derivedFromSingle (_ ≫ presentationToSingle π J φ (homDifferential J φ _ g)) = 0
  rw [derivedFromSingle_comp, hz, CategoryTheory.Limits.comp_zero]

private def extMapQuotient {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    ((ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of A (module π J φ))) →+
      (DerivedCategory.Ext.moduleFunctor
        (Algebra.naiveCotangentObject Λ (MvPolynomial ι Λ ⧸ J)) (1 : ℤ)).obj
        ((ModuleCat.restrictScalars φ.toRingHom).obj
          (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))) :=
  QuotientAddGroup.lift _ (extMapRepresentative π J φ)
      (extMapRepresentative_well_defined π J φ)

set_option backward.isDefEq.respectTransparency false in
private theorem extMapQuotient_map_smul {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (r : MvPolynomial ι Λ ⧸ J)
    (x : (ModuleCat.restrictScalars φ.toRingHom).obj (ModuleCat.of A (module π J φ))) :
    extMapQuotient π J φ (r • x) = r • extMapQuotient π J φ x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro f
  change extMapRepresentative π J φ ((φ r) • f) = r • extMapRepresentative π J φ f
  rw [moduleFunctor_smul]
  have h : presentationToSingle π J φ ((φ r) • f) = r • presentationToSingle π J φ f := by
    apply HomologicalComplex.to_single_hom_ext
    have hd : presentationDegreeOne π J φ ((φ r) • f) = r • presentationDegreeOne π J φ f := rfl
    simp only [presentationToSingle, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.smul_f_apply, hd, Linear.smul_comp]
  change derivedFromSingle (_ ≫ presentationToSingle π J φ ((φ r) • f)) = _
  rw [h, Linear.comp_smul, derivedFromSingle_map_smul]
  rfl

private theorem extMapQuotient_mk {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    extMapQuotient π J φ (Submodule.Quotient.mk f) = extMapRepresentative π J φ f := by rfl

/-- Linear comparison from the Hom-coker to `Ext¹_R(NL{R⁄Λ}, I)`. -/
def extMap {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    ((ModuleCat.restrictScalars φ.toRingHom).obj
        (ModuleCat.of A (module π J φ))) →ₗ[MvPolynomial ι Λ ⧸ J]
      (DerivedCategory.Ext.moduleFunctor
      (Algebra.naiveCotangentObject Λ (MvPolynomial ι Λ ⧸ J)) (1 : ℤ)).obj (((ModuleCat.restrictScalars φ.toRingHom).obj
      (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)))) where
  toFun := extMapQuotient π J φ
  map_add' := by
    intro x y
    exact (extMapQuotient π J φ).map_add x y
  map_smul' := extMapQuotient_map_smul π J φ

/-- `extMap` sends a Hom-coker class to the derived morphism of its presentation chain map. -/
theorem extMap_apply {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    extMap π J φ (Submodule.Quotient.mk f) =
      derivedFromSingle
        ((NaiveCotangent.generatorsHomotopyEquiv
      (Generators.self Λ (MvPolynomial ι Λ ⧸ J)) (Generators.naive (I := J))).hom ≫ presentationToSingle π J φ f) :=
  by
    change extMapQuotient π J φ (Submodule.Quotient.mk f) = _
    rw [extMapQuotient_mk]
    rfl

/-- Linear comparison from the Hom-coker to `Ext¹_R(NL{R⁄Λ}, I)`. -/
theorem extMap_bijective {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    Function.Bijective (extMap π J φ) := sorry

/-- The two-term tensor model of `NL{R⁄Λ} ⊗_R A` along `φ`. -/
def tensorModel {Λ ι A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    ChainComplex (ModuleCat A) ℕ :=
  -- Local instance justification (noncanonical choice): the R-algebra structure on A is induced by explicit φ; competing algebra maps prevent a global inferred choice.
  letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
  -- Local instance justification (noncanonical choice): the tower Λ → R → A is induced by φ.
  letI : IsScalarTower Λ (MvPolynomial ι Λ ⧸ J) A :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  NaiveCotangent.BaseChange.tensorModel (Generators.naive (I := J)).toExtension

/-- The degree-one map of the tensor model associated to a relation homomorphism. -/
private def tensorDegreeOne {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    (tensorModel J φ).X 1 ⟶ ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
  -- Local instance justification (noncanonical choice): the R-algebra structure on A is induced by explicit φ; competing algebra maps prevent a global inferred choice.
  letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
  -- Local instance justification (noncanonical choice): the tower Λ → R → A is induced by φ.
  letI : IsScalarTower Λ (MvPolynomial ι Λ ⧸ J) A :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  -- Local instance justification (noncanonical choice): I is an R-module along φ.
  letI : Module (MvPolynomial ι Λ ⧸ J) (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
    Module.compHom (RingHom.SquareZeroExtension.KernelModule π.toRingHom) φ.toRingHom
  -- Local instance justification (noncanonical choice): the R-action on I via φ is compatible with the A-action.
  letI : IsScalarTower (MvPolynomial ι Λ ⧸ J) A (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  ModuleCat.ofHom
    (LinearMap.liftBaseChange A
      { toFun := f.toFun
        map_add' := f.map_add
        map_smul' := f.map_smulₛₗ })

set_option backward.isDefEq.respectTransparency false in
/-- Differentials into degree one vanish after the tensor-model degree-one map. -/
private theorem tensorToSingle_d_comp {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : (tensorModel J φ).X 1 ⟶ ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))
    (i : ℕ) (hi : (ComplexShape.down ℕ).Rel i 1) :
    (tensorModel J φ).d i 1 ≫ f = 0 :=
  by
    have hi : i = 2 := hi.symm
    subst i
    have hd : (tensorModel J φ).d (1 + 1) 1 = 0 := by
      ext x
      rfl
    rw [hd]
    exact CategoryTheory.Limits.zero_comp

/-- Chain map from the tensor model to `I[1]`, zero in degree 0. -/
private def tensorToSingle {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    tensorModel J φ ⟶
      (HomologicalComplex.single (ModuleCat A) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :=
  HomologicalComplex.mkHomToSingle (tensorDegreeOne π J φ f)
    (tensorToSingle_d_comp π J φ (tensorDegreeOne π J φ f))

set_option backward.isDefEq.respectTransparency false in
private def baseChangeExtMapRepresentative {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom) →+
      (DerivedCategory.Ext.moduleFunctor
        (DerivedCategory.Q.obj ((tensorModel J φ).extend ComplexShape.embeddingDownNat))
        (1 : ℤ)).obj (ModuleCat.of A
          (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) where
  toFun f := derivedFromSingle (tensorToSingle π J φ f)
  map_zero' := by
    have h : tensorToSingle π J φ 0 = 0 := by
      apply HomologicalComplex.to_single_hom_ext
      have hd : tensorDegreeOne π J φ 0 = 0 := by
        letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
        letI : Module (MvPolynomial ι Λ ⧸ J)
            (RingHom.SquareZeroExtension.KernelModule π.toRingHom) := Module.compHom _ φ.toRingHom
        letI : IsScalarTower (MvPolynomial ι Λ ⧸ J) A
            (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        apply ModuleCat.hom_ext
        change (LinearMap.liftBaseChangeEquiv A)
          (0 : (Generators.naive (I := J)).toExtension.Cotangent →ₗ[MvPolynomial ι Λ ⧸ J]
            RingHom.SquareZeroExtension.KernelModule π.toRingHom) = 0
        exact (LinearMap.liftBaseChangeEquiv A).map_zero
      simp only [tensorToSingle, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.zero_f, hd, CategoryTheory.Limits.zero_comp]
    simp [h, derivedFromSingle, CategoryTheory.Limits.zero_comp]
  map_add' := by
    intro f g
    have h : tensorToSingle π J φ (f + g) = tensorToSingle π J φ f + tensorToSingle π J φ g := by
      apply HomologicalComplex.to_single_hom_ext
      have hd : tensorDegreeOne π J φ (f + g) = tensorDegreeOne π J φ f + tensorDegreeOne π J φ g := by
        letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
        letI : Module (MvPolynomial ι Λ ⧸ J)
            (RingHom.SquareZeroExtension.KernelModule π.toRingHom) := Module.compHom _ φ.toRingHom
        letI : IsScalarTower (MvPolynomial ι Λ ⧸ J) A
            (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        let f' : (Generators.naive (I := J)).toExtension.Cotangent →ₗ[MvPolynomial ι Λ ⧸ J]
            RingHom.SquareZeroExtension.KernelModule π.toRingHom :=
          { toFun := f.toFun, map_add' := f.map_add, map_smul' := f.map_smulₛₗ }
        let g' : (Generators.naive (I := J)).toExtension.Cotangent →ₗ[MvPolynomial ι Λ ⧸ J]
            RingHom.SquareZeroExtension.KernelModule π.toRingHom :=
          { toFun := g.toFun, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
        apply ModuleCat.hom_ext
        change (LinearMap.liftBaseChangeEquiv A) (f' + g') =
          (LinearMap.liftBaseChangeEquiv A) f' + (LinearMap.liftBaseChangeEquiv A) g'
        exact (LinearMap.liftBaseChangeEquiv A).map_add f' g'
      simp only [tensorToSingle, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.add_f_apply, hd, Preadditive.add_comp]
    simp [h, derivedFromSingle, HomologicalComplex.extendMap_add,
      Functor.map_add, Preadditive.add_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeExtMapRepresentative_well_defined {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    (LinearMap.range (homDifferential J φ
      (RingHom.SquareZeroExtension.KernelModule π.toRingHom))).toAddSubgroup ≤
      (baseChangeExtMapRepresentative π J φ).ker := by
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
  letI : IsScalarTower Λ (MvPolynomial ι Λ ⧸ J) A :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  letI : Module (MvPolynomial ι Λ ⧸ J)
      (RingHom.SquareZeroExtension.KernelModule π.toRingHom) := Module.compHom _ φ.toRingHom
  letI : IsScalarTower (MvPolynomial ι Λ ⧸ J) A
      (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let g' : (Generators.naive (I := J)).toExtension.CotangentSpace →ₗ[MvPolynomial ι Λ ⧸ J]
      RingHom.SquareZeroExtension.KernelModule π.toRingHom :=
    { toFun := g.toFun, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
  let s : (tensorModel J φ).X 0 ⟶
      ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
    ModuleCat.ofHom (g'.liftBaseChange A)
  change derivedFromSingle (tensorToSingle π J φ (homDifferential J φ _ g)) = 0
  apply derivedFromSingle_eq_zero_of_boundary _ s
  rw [tensorToSingle, HomologicalComplex.mkHomToSingle_f]
  rw [← Category.assoc]
  apply congrArg (fun t ↦ t ≫ (HomologicalComplex.singleObjXSelf
    (ComplexShape.down ℕ) 1
      (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom))).inv)
  apply ModuleCat.hom_ext
  change (LinearMap.liftBaseChange A
    (g'.comp (Generators.naive (I := J)).toExtension.cotangentComplex)) =
      (g'.liftBaseChange A).comp
        (LinearMap.baseChange A (Generators.naive (I := J)).toExtension.cotangentComplex)
  apply TensorProduct.AlgebraTensorModule.ext
  intro a y
  rfl

private def baseChangeExtMapQuotient {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    module π J φ →+
      (DerivedCategory.Ext.moduleFunctor
        (DerivedCategory.Q.obj ((tensorModel J φ).extend ComplexShape.embeddingDownNat))
        (1 : ℤ)).obj (ModuleCat.of A
          (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :=
  QuotientAddGroup.lift _ (baseChangeExtMapRepresentative π J φ)
    (baseChangeExtMapRepresentative_well_defined π J φ)

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeExtMapQuotient_map_smul {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (r : A) (x : module π J φ) :
    baseChangeExtMapQuotient π J φ (r • x) = r • baseChangeExtMapQuotient π J φ x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro f
  change baseChangeExtMapRepresentative π J φ (r • f) =
    r • baseChangeExtMapRepresentative π J φ f
  rw [moduleFunctor_smul]
  have h : tensorToSingle π J φ (r • f) = r • tensorToSingle π J φ f := by
    apply HomologicalComplex.to_single_hom_ext
    have hd : tensorDegreeOne π J φ (r • f) = r • tensorDegreeOne π J φ f := by
      letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
      letI : Module (MvPolynomial ι Λ ⧸ J)
          (RingHom.SquareZeroExtension.KernelModule π.toRingHom) := Module.compHom _ φ.toRingHom
      letI : IsScalarTower (MvPolynomial ι Λ ⧸ J) A
          (RingHom.SquareZeroExtension.KernelModule π.toRingHom) :=
        IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      let f' : (Generators.naive (I := J)).toExtension.Cotangent →ₗ[MvPolynomial ι Λ ⧸ J]
          RingHom.SquareZeroExtension.KernelModule π.toRingHom :=
        { toFun := f.toFun, map_add' := f.map_add, map_smul' := f.map_smulₛₗ }
      apply ModuleCat.hom_ext
      change (LinearMap.liftBaseChangeEquiv A) (r • f') =
        r • (LinearMap.liftBaseChangeEquiv A) f'
      exact (LinearMap.liftBaseChangeEquiv A).map_smul r f'
    simp only [tensorToSingle, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.smul_f_apply, hd, Linear.smul_comp]
  change derivedFromSingle (tensorToSingle π J φ (r • f)) = _
  rw [h, derivedFromSingle_map_smul]
  rfl

private theorem baseChangeExtMapQuotient_mk {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    baseChangeExtMapQuotient π J φ (Submodule.Quotient.mk f) =
      baseChangeExtMapRepresentative π J φ f := by rfl

/-- Linear comparison from the Hom-coker to `Ext¹_A(NL{R⁄Λ} ⊗_R A, I)`. -/
def baseChangeExtMap {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    module π J φ →ₗ[A]
      (DerivedCategory.Ext.moduleFunctor
        (DerivedCategory.Q.obj ((tensorModel J φ).extend ComplexShape.embeddingDownNat))
        (1 : ℤ)).obj (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) where
  toFun := baseChangeExtMapQuotient π J φ
  map_add' := by
    intro x y
    exact (baseChangeExtMapQuotient π J φ).map_add x y
  map_smul' := baseChangeExtMapQuotient_map_smul π J φ

/-- `baseChangeExtMap` sends a Hom-coker class to the derived morphism of its tensor chain map. -/
theorem baseChangeExtMap_apply {Λ ι A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A)
    (f : relationHom J φ (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :
    baseChangeExtMap π J φ (Submodule.Quotient.mk f) =
      derivedFromSingle (tensorToSingle π J φ f) :=
  by
    change baseChangeExtMapQuotient π J φ (Submodule.Quotient.mk f) = _
    rw [baseChangeExtMapQuotient_mk]
    rfl

/-- Linear comparison from the Hom-coker to `Ext¹_A(NL{R⁄Λ} ⊗_R A, I)`. -/
theorem baseChangeExtMap_bijective {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    Function.Bijective (baseChangeExtMap π J φ) := sorry

/-- The obstruction module identifies with the free-coordinate Hom cokernel and both derived Ext modules. -/
theorem module_spec {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    Function.Bijective (homCokerMap π J φ) ∧
      Function.Bijective (extMap π J φ) ∧
      Function.Bijective (baseChangeExtMap π J φ) :=
  ⟨homCokerMap_bijective π J φ, extMap_bijective π J φ, baseChangeExtMap_bijective π J φ⟩

/-- The structure map of `π.toRingHom.toAlgebra` is surjective. -/
private theorem squareZero_algebraMap_surjective {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    Function.Surjective (@algebraMap A' A _ _ (π.toRingHom.toAlgebra)) :=
  (inferInstance : π.toRingHom.IsSquareZeroExtension).surjective

/-- The empty-generator presentation of a square-zero surjection. -/
private def squareZeroPresentation {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    @Generators A' A PEmpty.{u + 1} _ _ (π.toRingHom.toAlgebra) :=
  @Generators.ofSurjectiveAlgebraMap A' A _ _ (π.toRingHom.toAlgebra)
    (squareZero_algebraMap_surjective π)

/-- The two-term naive cotangent complex of the empty presentation of `π`. -/
private abbrev squareZeroComplex {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    ChainComplex (ModuleCat A) ℕ :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  Extension.NaiveCotangent.complex (squareZeroPresentation π).toExtension

/-- The lifted conormal module of the empty presentation of `π`. -/
private abbrev squareZeroLift {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] : Type u :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  Extension.NaiveCotangent.Lift (squareZeroPresentation π).toExtension

/-- The cotangent space of a square-zero empty presentation is a subsingleton. -/
private theorem squareZero_cotangentSpace_subsingleton {Λ A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
    letI : Algebra A' A := π.toRingHom.toAlgebra
    Subsingleton (squareZeroPresentation π).toExtension.CotangentSpace :=
  by
    letI : Algebra A' A := π.toRingHom.toAlgebra
    exact (squareZeroPresentation π).cotangentSpaceBasis.repr.injective.subsingleton

/-- Canonical homotopy equivalence from `NL{A⁄A'}` to the empty-generator presentation complex. -/
private def homotopyEquiv_squareZero {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    HomotopyEquiv (RingHom.naiveCotangent π.toRingHom) (squareZeroComplex π) :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  Extension.NaiveCotangent.generatorsHomotopyEquiv
    (Generators.self A' A) (squareZeroPresentation π)

set_option backward.isDefEq.respectTransparency false in
/-- The differential into the degree-one projection of the empty presentation vanishes. -/
private theorem squareZeroToSingle_d_comp {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension] :
    -- Local instance justification (noncanonical choice): explicit π selects the A'-algebra structure on A.
    letI : Algebra A' A := π.toRingHom.toAlgebra
    ∀ (i : ℕ) (hi : (ComplexShape.down ℕ).Rel i 1),
      (squareZeroComplex π).d i 1 ≫
        (@Extension.NaiveCotangent.componentOneIso A' A _ _
          (π.toRingHom.toAlgebra) (squareZeroPresentation π).toExtension).hom = 0 :=
  by
    letI : Algebra A' A := π.toRingHom.toAlgebra
    intro i hi
    have hi : i = 2 := hi.symm
    subst i
    have hd : (squareZeroComplex π).d (1 + 1) 1 = 0 := by
      ext x
      rfl
    rw [hd]
    exact CategoryTheory.Limits.zero_comp

/-- The empty-presentation complex maps to its degree-one single complex. -/
private def squareZeroToSingle {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    squareZeroComplex π ⟶
      ((HomologicalComplex.single (ModuleCat A) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of A (squareZeroLift π))) :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  HomologicalComplex.mkHomToSingle
    (Extension.NaiveCotangent.componentOneIso
      (squareZeroPresentation π).toExtension).hom
    (squareZeroToSingle_d_comp π)

set_option backward.isDefEq.respectTransparency false in
private def squareZeroLiftRepresentative {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    (letI : Algebra A' A := π.toRingHom.toAlgebra;
      (squareZeroPresentation π).ker →+ (RingHom.ker π.toRingHom).Cotangent) := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  exact {
  toFun f := Ideal.toCotangent (RingHom.ker π.toRingHom) ⟨constantCoeff f.1, by
    have h := (squareZeroPresentation π).aeval_val_eq_zero f.property
    rw [show (squareZeroPresentation π).val = 0 from Subsingleton.elim _ _,
      MvPolynomial.aeval_zero] at h
    exact h⟩
  map_zero' := by
    convert (Ideal.toCotangent (RingHom.ker π.toRingHom)).map_zero using 1
    apply congrArg (Ideal.toCotangent (RingHom.ker π.toRingHom))
    apply Subtype.ext
    exact map_zero constantCoeff
  map_add' := by
    intro f g
    rw [← map_add]
    apply congrArg (Ideal.toCotangent (RingHom.ker π.toRingHom))
    apply Subtype.ext
    exact map_add constantCoeff f.1 g.1
  }

set_option backward.isDefEq.respectTransparency false in
private theorem squareZeroLiftRepresentative_well_defined {Λ A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension] :
    (letI : Algebra A' A := π.toRingHom.toAlgebra;
      ((squareZeroPresentation π).ker • ⊤ :
        Submodule (squareZeroPresentation π).Ring (squareZeroPresentation π).ker).toAddSubgroup ≤
        (squareZeroLiftRepresentative π).ker) := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  have hc (f : (squareZeroPresentation π).ker) :
      constantCoeff f.1 ∈ RingHom.ker π.toRingHom := by
    have h := (squareZeroPresentation π).aeval_val_eq_zero f.property
    rw [show (squareZeroPresentation π).val = 0 from Subsingleton.elim _ _,
      MvPolynomial.aeval_zero] at h
    exact h
  intro x hx
  change squareZeroLiftRepresentative π x = 0
  change x ∈ ((squareZeroPresentation π).ker • ⊤ :
    Submodule (squareZeroPresentation π).Ring (squareZeroPresentation π).ker) at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b _
    change Ideal.toCotangent (RingHom.ker π.toRingHom)
      ⟨constantCoeff (a * b.1), _⟩ = 0
    apply (Ideal.toCotangent_eq_zero _ _).mpr
    change constantCoeff (a * b.1) ∈ RingHom.ker π.toRingHom ^ 2
    rw [map_mul, pow_two]
    exact Ideal.mul_mem_mul (hc ⟨a, ha⟩) (hc b)
  · intro a b ha hb
    simp only [map_add, ha, hb, add_zero]

private def squareZeroLiftQuotient {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    squareZeroLift π →+ (RingHom.ker π.toRingHom).Cotangent := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  exact {
  toFun x := QuotientAddGroup.lift _ (squareZeroLiftRepresentative π)
      (squareZeroLiftRepresentative_well_defined π) ((NaiveCotangent.liftEquiv
        (squareZeroPresentation π).toExtension x).val)
  map_zero' := by
    rw [map_zero, Cotangent.val_zero]
    exact (QuotientAddGroup.lift _ _ _).map_zero
  map_add' := by
    intro x y
    rw [(NaiveCotangent.liftEquiv (squareZeroPresentation π).toExtension).map_add,
      Cotangent.val_add]
    exact (QuotientAddGroup.lift _ _ _).map_add _ _
  }

set_option backward.isDefEq.respectTransparency false in
private theorem squareZeroLiftQuotient_map_smul {Λ A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (r : A) (x : squareZeroLift π) :
    squareZeroLiftQuotient π (r • x) = r • squareZeroLiftQuotient π x := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  let P := (squareZeroPresentation π).toExtension
  let q := QuotientAddGroup.lift _ (squareZeroLiftRepresentative π)
    (squareZeroLiftRepresentative_well_defined π)
  change q ((NaiveCotangent.liftEquiv P (r • x)).val) =
    r • q ((NaiveCotangent.liftEquiv P x).val)
  rw [map_smul, Cotangent.val_smul]
  obtain ⟨f, hf⟩ := Ideal.toCotangent_surjective P.ker
    ((NaiveCotangent.liftEquiv P x).val)
  rw [← hf, ← map_smul]
  change Ideal.toCotangent (RingHom.ker π.toRingHom)
    ⟨constantCoeff (P.σ r * f.1), _⟩ =
      (π.toRingHom.quotientKerEquivOfSurjective
        (squareZero_algebraMap_surjective π)).symm r •
          Ideal.toCotangent (RingHom.ker π.toRingHom) ⟨constantCoeff f.1, _⟩
  have hs : (π.toRingHom.quotientKerEquivOfSurjective
      (squareZero_algebraMap_surjective π)).symm r =
        Ideal.Quotient.mk (RingHom.ker π.toRingHom) (constantCoeff (P.σ r)) := by
    apply (π.toRingHom.quotientKerEquivOfSurjective
      (squareZero_algebraMap_surjective π)).injective
    rw [RingEquiv.apply_symm_apply, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have h := P.algebraMap_σ r
    change aeval (squareZeroPresentation π).val (P.σ r) = r at h
    rw [show (squareZeroPresentation π).val = 0 from Subsingleton.elim _ _,
      MvPolynomial.aeval_zero] at h
    exact h.symm
  rw [hs]
  change _ = (algebraMap A' (A' ⧸ RingHom.ker π.toRingHom)
    (constantCoeff (P.σ r))) • _
  rw [algebraMap_smul, ← map_smul]
  apply congrArg (Ideal.toCotangent (RingHom.ker π.toRingHom))
  apply Subtype.ext
  exact map_mul constantCoeff _ _

private def squareZeroLiftToKernel {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    squareZeroLift π →ₗ[A] RingHom.SquareZeroExtension.KernelModule π.toRingHom :=
  letI : Algebra A' A := π.toRingHom.toAlgebra
  { toFun := fun x ↦
      (RingHom.SquareZeroExtension.toCotangentEquiv π.toRingHom).symm
        (squareZeroLiftQuotient π x)
    map_add' := by
      intro x y
      rw [map_add]
      exact (RingHom.SquareZeroExtension.toCotangentEquiv π.toRingHom).symm.map_add _ _
    map_smul' := by
      intro r x
      rw [squareZeroLiftQuotient_map_smul]
      simpa using (RingHom.SquareZeroExtension.toCotangentEquiv π.toRingHom).symm.map_smul r
        (squareZeroLiftQuotient π x) }

set_option backward.isDefEq.respectTransparency false in
/-- Identification of the lifted conormal module of `π` with the square-zero kernel. -/
private theorem squareZeroLiftToKernel_bijective {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    Function.Bijective (squareZeroLiftToKernel π) := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  let P := (squareZeroPresentation π).toExtension
  let e := RingHom.SquareZeroExtension.toCotangentEquiv π.toRingHom
  constructor
  · apply (injective_iff_map_eq_zero (squareZeroLiftToKernel π)).mpr
    intro x hx
    have hq : squareZeroLiftQuotient π x = 0 := by
      have h := congrArg e hx
      change e (e.symm (squareZeroLiftQuotient π x)) = e 0 at h
      simpa using h
    obtain ⟨f, hf⟩ := Cotangent.mk_surjective (NaiveCotangent.liftEquiv P x)
    change (QuotientAddGroup.lift _ (squareZeroLiftRepresentative π)
      (squareZeroLiftRepresentative_well_defined π))
        ((NaiveCotangent.liftEquiv P x).val) = 0 at hq
    rw [← hf] at hq
    change Ideal.toCotangent (RingHom.ker π.toRingHom)
      ⟨constantCoeff f.1, _⟩ = 0 at hq
    have hc := (Ideal.toCotangent_eq_zero _ _).mp hq
    change constantCoeff f.1 ∈ RingHom.ker π.toRingHom ^ 2 at hc
    rw [RingHom.IsSquareZeroExtension.ker_sq_eq_bot (f := π.toRingHom)] at hc
    have hf0 : f = 0 := by
      apply Subtype.ext
      calc
        f.1 = C (constantCoeff f.1) :=
          ((MvPolynomial.isEmptyRingEquiv A' PEmpty).symm_apply_apply f.1).symm
        _ = 0 := by rw [Ideal.mem_bot.mp hc, map_zero]
    apply (NaiveCotangent.liftEquiv P).injective
    rw [← hf, hf0, map_zero, map_zero]
  · intro y
    let f : P.ker := ⟨C y.1, by
      change aeval (squareZeroPresentation π).val (C y.1) = 0
      rw [MvPolynomial.aeval_C]
      change π.toRingHom y.1 = 0
      exact y.2⟩
    refine ⟨(NaiveCotangent.liftEquiv P).symm (Cotangent.mk f), ?_⟩
    apply e.injective
    change e (e.symm (squareZeroLiftQuotient π
      ((NaiveCotangent.liftEquiv P).symm (Cotangent.mk f)))) = e y
    rw [LinearEquiv.apply_symm_apply]
    change (QuotientAddGroup.lift _ (squareZeroLiftRepresentative π)
      (squareZeroLiftRepresentative_well_defined π))
        ((NaiveCotangent.liftEquiv P
          ((NaiveCotangent.liftEquiv P).symm (Cotangent.mk f))).val) = e y
    rw [LinearEquiv.apply_symm_apply]
    change Ideal.toCotangent (RingHom.ker π.toRingHom)
      ⟨constantCoeff (C y.1), _⟩ = Ideal.toCotangent (RingHom.ker π.toRingHom) y
    apply congrArg (Ideal.toCotangent (RingHom.ker π.toRingHom))
    apply Subtype.ext
    exact MvPolynomial.constantCoeff_C _ _

/-- The square-zero naive cotangent complex maps canonically to its kernel in degree one. -/
def squareZeroToKernel {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A)
    [π.toRingHom.IsSquareZeroExtension] :
    RingHom.naiveCotangent π.toRingHom ⟶
      (HomologicalComplex.single (ModuleCat A) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :=
  (homotopyEquiv_squareZero π).hom ≫ squareZeroToSingle π ≫
    (HomologicalComplex.single (ModuleCat A) (ComplexShape.down ℕ) 1).map
      (ModuleCat.ofHom (squareZeroLiftToKernel π))

/-- The canonical map to the square-zero kernel is a quasi-isomorphism. -/
instance instQuasiIsoSquareZeroToKernel {Λ A' A : Type u}
    [CommRing Λ] [CommRing A'] [CommRing A] [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension] :
    QuasiIso (squareZeroToKernel π) := by
  letI : Algebra A' A := π.toRingHom.toAlgebra
  haveI : IsIso (ModuleCat.ofHom (squareZeroLiftToKernel π)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (squareZeroLiftToKernel_bijective π)
  haveI : IsIso (squareZeroToSingle π) := by
    haveI : ∀ n, IsIso ((squareZeroToSingle π).f n) := by
      intro n
      rcases n with _ | (_ | n)
      · letI : Subsingleton (squareZeroPresentation π).toExtension.CotangentSpace :=
          squareZero_cotangentSpace_subsingleton π
        have hz : CategoryTheory.Limits.IsZero ((squareZeroComplex π).X 0) :=
          (ModuleCat.isZero_of_subsingleton
            (ModuleCat.of A (squareZeroPresentation π).toExtension.CotangentSpace)).of_iso
              (NaiveCotangent.componentZeroIso (squareZeroPresentation π).toExtension)
        exact hz.isIso
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)) _
      · dsimp only [squareZeroToSingle]
        rw [HomologicalComplex.mkHomToSingle_f]
        infer_instance
      · have hz : CategoryTheory.Limits.IsZero ((squareZeroComplex π).X (n + 2)) :=
          (ModuleCat.isZero_of_subsingleton (ModuleCat.of A PUnit)).of_iso
            (NaiveCotangent.componentSuccSuccIsoUnit
              (squareZeroPresentation π).toExtension n)
        exact hz.isIso
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)) _
    exact HomologicalComplex.Hom.isIso_of_components _
  unfold squareZeroToKernel
  infer_instance

/-- Source-changing comparison `NL{A⁄Λ} ⟶ NL{A⁄A'}` along `π`. -/
private def toSquareZero {Λ A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A] (π : A' →ₐ[Λ] A) :
    NL{A ⁄ Λ} ⟶ @Algebra.naiveCotangent A' A _ _ π.toRingHom.toAlgebra :=
  -- Local instance justification (noncanonical choice): the A'-algebra structure on A is induced by explicit π; competing algebra maps prevent a global inferred choice.
  letI : Algebra A' A := π.toRingHom.toAlgebra
  -- Local instance justification (noncanonical choice): the tower Λ → A' → A is induced by π.
  letI : IsScalarTower Λ A' A := IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
  NaiveCotangent.chainMap
    (Generators.defaultHom (Generators.self Λ A) (Generators.self A' A)).toExtensionHom

/-- Target-changing comparison from the tensor model of `R` to `NL{A⁄Λ}`. -/
private def toTarget {Λ ι A : Type u} [CommRing Λ] [CommRing A] [Algebra Λ A]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    tensorModel J φ ⟶ Algebra.naiveCotangent Λ A :=
  -- Local instance justification (noncanonical choice): the R-algebra structure on A is induced by explicit φ; competing algebra maps prevent a global inferred choice.
  letI : Algebra (MvPolynomial ι Λ ⧸ J) A := φ.toRingHom.toAlgebra
  -- Local instance justification (noncanonical choice): the tower Λ → R → A is induced by φ.
  letI : IsScalarTower Λ (MvPolynomial ι Λ ⧸ J) A :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  (NaiveCotangent.BaseChange.scalarExtensionIsoTensorModel
      (Generators.naive (I := J)).toExtension).inv ≫
    NaiveCotangent.ExtendScalars.map
      (Generators.defaultHom (Generators.naive (I := J)) (Generators.self Λ A)).toExtensionHom

/-- The chain-level composite `NL{R⁄Λ} ⊗_R A ⟶ NL{A⁄Λ} ⟶ NL{A⁄A'} ⟶ I[1]`. -/
private def compositionChain {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    tensorModel J φ ⟶
      (HomologicalComplex.single (ModuleCat A) (ComplexShape.down ℕ) 1).obj
        (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)) :=
  toTarget J φ ≫ toSquareZero π ≫ squareZeroToKernel π

/-- The derived morphism `NL{R⁄Λ} ⊗_R A ⟶ I[1]` in `D(A)`. -/
public def composition {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    DerivedCategory.Q.obj ((tensorModel J φ).extend ComplexShape.embeddingDownNat) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat A) (0 : ℤ)).obj
        (ModuleCat.of A (RingHom.SquareZeroExtension.KernelModule π.toRingHom)))⟦(1 : ℤ)⟧ :=
  derivedFromSingle (compositionChain π J φ)

/-- The obstruction class equals the derived composition under the Ext identification. -/
theorem eq_composition {Λ ι A' A : Type u} [CommRing Λ] [CommRing A'] [CommRing A]
    [Algebra Λ A'] [Algebra Λ A]
    (π : A' →ₐ[Λ] A) [π.toRingHom.IsSquareZeroExtension]
    (J : Ideal (MvPolynomial ι Λ)) (φ : (MvPolynomial ι Λ ⧸ J) →ₐ[Λ] A) :
    baseChangeExtMap π J φ (obstruction π J φ) = composition π J φ :=
  sorry

end Algebra.NaiveCotangent.Obstruction
