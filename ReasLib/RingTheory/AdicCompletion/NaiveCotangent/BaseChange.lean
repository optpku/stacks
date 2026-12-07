module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.BaseChange.Presentation

/-!
# Canonical chain map of completed naive cotangent complexes under pair base change

Scalar extension of `NL_{B1/A1}^∧` along `B1 → (B1 ⊗[A1] A2)^∧`, followed by
the Jacobian/conormal comparison attached to a same-variable presentation of
the completed base change, yields a chain map
`NL_{B1/A1}^∧ ⊗_{B1} B2 ⟶ NL_{B2/A2}^∧`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open Algebra.Extension
open Algebra.NaiveCotangent.Adic
open Algebra.TopologicallyFiniteType
open CommAlgCat.TopologicallyFiniteType (includeLeftToCompletion)

namespace Algebra.NaiveCotangent.Adic

namespace BaseChange

variable {A1 A2 B1 ι : Type u}
variable [CommRing A1] [CommRing A2] [Algebra A1 A2] [CommRing B1] [Algebra A1 B1]

/-- Coordinatewise application of `includeLeftToCompletion`, as a morphism into
the restriction of scalars of `ι → (B1 ⊗[A1] A2)^∧`. -/
def onVars (I2 : Ideal A2) :
    ModuleCat.of B1 (ι → B1) ⟶
      (ModuleCat.restrictScalars
          (algebraMap B1 (completedBaseChange A1 I2 B1))).obj
        (ModuleCat.of (completedBaseChange A1 I2 B1)
          (ι → completedBaseChange A1 I2 B1)) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars
      (algebraMap B1 (completedBaseChange A1 I2 B1))).obj
        (ModuleCat.of (completedBaseChange A1 I2 B1)
          (ι → completedBaseChange A1 I2 B1)))
    { toFun := fun dx i => includeLeftToCompletion I2 B1 (dx i)
      map_add' := by
        intro dx dy
        funext i
        exact map_add (includeLeftToCompletion I2 B1) (dx i) (dy i)
      map_smul' := by
        intro b dx
        funext i
        exact map_mul (includeLeftToCompletion I2 B1) b (dx i) }

/-- `onVars` applies `includeLeftToCompletion` coordinatewise. -/
theorem onVars_apply (I2 : Ideal A2) (dx : ι → B1) (i : ι) :
    (onVars I2).hom dx i =
      (includeLeftToCompletion I2 B1 : B1 →+* completedBaseChange A1 I2 B1) (dx i) :=
  rfl

/-- The scalar extension `NL_{B1/A1}^∧ ⊗_{B1} (B1 ⊗[A1] A2)^∧` of a completed
naive cotangent complex. -/
def scalarExtension (I1 : Ideal A1) (I2 : Ideal A2)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    ChainComplex (ModuleCat (completedBaseChange A1 I2 B1)) ℕ :=
  ((ModuleCat.extendScalars
        (algebraMap B1 (completedBaseChange A1 I2 B1))).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
    (naiveCotangent I1 P)

/-- The differential of `NL_{B1/A1}^∧ ⊗_{B1} B2` in degrees `1 → 0` is the
scalar extension of the Jacobian of `P`. -/
theorem scalarExtension_d_one_zero (I1 : Ideal A1) (I2 : Ideal A2)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).d 1 0 =
      (ModuleCat.extendScalars
          (algebraMap B1 (completedBaseChange A1 I2 B1))).map
        ((naiveCotangent I1 P).d 1 0) := by
  rfl

/-- The degree-zero component of the canonical comparison, as the adjunct of
`onVars`. -/
def chainMapZero (I1 : Ideal A1) (I2 : Ideal A2)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).X 0 ⟶
      ModuleCat.of (completedBaseChange A1 I2 B1)
        (ι → completedBaseChange A1 I2 B1) :=
  ((ModuleCat.extendRestrictScalarsAdj
        (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv _ _).symm
    (onVars I2)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of the finite coordinate module gives a bijective
    degree-zero comparison map. -/
theorem chainMapZero_bijective (I1 : Ideal A1) (I2 : Ideal A2)
    [IsNoetherianRing A1] [IsNoetherianRing A2]
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    Function.Bijective (chainMapZero I1 I2 P).hom := by
  classical
  letI : Algebra B1 (completedBaseChange A1 I2 B1) :=
    Algebra.TopologicallyFiniteType.instAlgebraLeft (A1 := A1) I2 B1
  letI : Module B1 (completedBaseChange A1 I2 B1) := Algebra.toModule
  let e := TensorProduct.piScalarRight B1 (completedBaseChange A1 I2 B1)
    (completedBaseChange A1 I2 B1) ι
  have he : chainMapZero I1 I2 P = ModuleCat.ofHom e.toLinearMap := by
    apply ((ModuleCat.extendRestrictScalarsAdj
      (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv _ _).injective
    rw [chainMapZero, Equiv.apply_symm_apply]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro dx
    funext i
    change includeLeftToCompletion I2 B1 (dx i) =
      (e ((1 : completedBaseChange A1 I2 B1) ⊗ₜ[B1] dx)) i
    simp only [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, mul_one] <;> with_reducible_and_instances rfl
  rw [he]
  exact e.bijective

/-- A finite-stage representative also represents the completed partial derivative. -/
private theorem eval_pderiv_of_eval_eq
    {A : Type u} [CommRing A] (I : Ideal A) (i : ι) (n : ℕ)
    (x : polynomialCompletion A I ι) (g : MvPolynomial ι A)
    (hx : AdicCompletion.evalₐ (polynomialIdeal A I ι) n x = Ideal.Quotient.mk _ g) :
    AdicCompletion.evalₐ (polynomialIdeal A I ι) n (pderiv I i x) =
      Ideal.Quotient.mk _ (MvPolynomial.pderiv i g) := by
  have hraw : AdicCompletion.eval (polynomialIdeal A I ι) (MvPolynomial ι A) n x =
      Submodule.Quotient.mk g := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval (polynomialIdeal A I ι) x
      (le_of_eq (Ideal.mul_top _).symm), hx]
    rfl
  rw [← AdicCompletion.factor_eval_eq_evalₐ (polynomialIdeal A I ι)
    (pderiv I i x) (le_of_eq (Ideal.mul_top _))]
  rw [eval_pderiv]
  rw [hraw, pderivStage_mk]
  rfl

/-- Same-variable coefficient extension commutes with completed partial differentiation. -/
theorem pderiv_polynomialMap (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (i : ι)
    (x : polynomialCompletion A1 I1 ι) :
    pderiv I2 i (Presentation.polynomialMap I1 I2 hc hI x) =
      Presentation.polynomialMap I1 I2 hc hI (pderiv I1 i x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (polynomialIdeal A1 I1 ι) (c * n) x)
  have hx : AdicCompletion.evalₐ (polynomialIdeal A2 I2 ι) n
      (Presentation.polynomialMap I1 I2 hc hI x) =
      Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A1 A2) g) := by
    simp [Presentation.polynomialMap, Presentation.polynomialMapStage, ← hg]
  rw [eval_pderiv_of_eval_eq I2 i n _ _ hx]
  simp [Presentation.polynomialMap, Presentation.polynomialMapStage,
    eval_pderiv_of_eval_eq I1 i (c * n) x g hg.symm, MvPolynomial.pderiv_map]

variable [IsNoetherianRing A1] [IsNoetherianRing A2]

/-- The degree-one component of the canonical comparison, as the adjunct of
`Cotangent.map toBaseChangeHom`. -/
def chainMapOne (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).X 1 ⟶
      ModuleCat.of (completedBaseChange A1 I2 B1)
        (Presentation.baseChange I1 I2 hc hI hI2 P).toExtension.Cotangent :=
  ((ModuleCat.extendRestrictScalarsAdj
        (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv _ _).symm
    (ModuleCat.ofHom (Cotangent.map (Presentation.toBaseChangeHom I1 I2 hc hI hI2 P)))

set_option backward.isDefEq.respectTransparency false in
/-- The conormal map and the coordinate map commute with the completed Jacobian. -/
theorem jacobian_toBaseChangeHom (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) (x : P.toExtension.Cotangent) :
    jacobian (Presentation.baseChange I1 I2 hc hI hI2 P)
        (Cotangent.map (Presentation.toBaseChangeHom I1 I2 hc hI hI2 P) x) =
      (onVars (A1 := A1) I2).hom (jacobian P x) := by
  obtain ⟨g, rfl⟩ := Cotangent.mk_surjective x
  funext i
  rw [Cotangent.map_mk, jacobian_apply, onVars_apply, jacobian_apply]
  change (Presentation.baseChange I1 I2 hc hI hI2 P).toAlgHom
      (pderiv I2 i (Presentation.polynomialMap I1 I2 hc hI g.val)) = _
  rw [pderiv_polynomialMap, Presentation.baseChange_toAlgHom_polynomialMap]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical chain map
`NL_{B1/A1}^∧ ⊗_{B1} (B1 ⊗[A1] A2)^∧ ⟶ NL_{(B1 ⊗[A1] A2)^∧ / A2}^∧`
induced by coefficient extension of a same-variable presentation. -/
def chainMap (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    scalarExtension I1 I2 P ⟶
      naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P) where
  f
    | 0 => chainMapZero I1 I2 P
    | 1 => chainMapOne I1 I2 hc hI hI2 P
    | _ + 2 => 0
  comm' := by
    intro i j hij
    change j + 1 = i at hij
    subst i
    cases j with
    | zero =>
      change chainMapOne I1 I2 hc hI hI2 P ≫
          (naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P)).d 1 0 =
        (scalarExtension I1 I2 P).d 1 0 ≫ chainMapZero I1 I2 P
      rw [scalarExtension_d_one_zero, complex_d_one_zero, complex_d_one_zero]
      change chainMapOne I1 I2 hc hI hI2 P ≫
          ModuleCat.ofHom (jacobian (Presentation.baseChange I1 I2 hc hI hI2 P)) =
        (ModuleCat.extendScalars (algebraMap B1 (completedBaseChange A1 I2 B1))).map
          (ModuleCat.ofHom (jacobian P)) ≫ chainMapZero I1 I2 P
      dsimp only [chainMapOne, chainMapZero]
      symm
      apply (ModuleCat.extendRestrictScalarsAdj
        (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv_naturality_right_square
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (jacobian_toBaseChangeHom I1 I2 hc hI hI2 P x).symm
    | succ n =>
      have hd : (naiveCotangent I1 P).d (n + 2) (n + 1) = 0 := by
        simp [naiveCotangent, complex, ChainComplex.mk'_d]
      change 0 ≫ _ =
        (ModuleCat.extendScalars (algebraMap B1 (completedBaseChange A1 I2 B1))).map
          ((naiveCotangent I1 P).d (n + 2) (n + 1)) ≫ _
      rw [hd, Functor.map_zero, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.zero_comp]

/-- The degree-zero component of the canonical chain map is the adjunct of
`onVars`. -/
theorem chainMap_f_zero (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (chainMap I1 I2 hc hI hI2 P).f 0 = chainMapZero I1 I2 P := by
  rfl

/-- The degree-one component of the canonical chain map is the adjunct of
`Cotangent.map toBaseChangeHom`. -/
theorem chainMap_f_one (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (chainMap I1 I2 hc hI hI2 P).f 1 = chainMapOne I1 I2 hc hI hI2 P := by
  rfl

/-- The induced map on `H^0`, i.e. homology in degree `0`. -/
def homologyZero (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).homology 0 ⟶
      (naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P)).homology 0 :=
  HomologicalComplex.homologyMap (chainMap I1 I2 hc hI hI2 P) 0

/-- The induced map on `H^{-1}`, i.e. homology in degree `1`. -/
def homologyOne (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    (scalarExtension I1 I2 P).homology 1 ⟶
      (naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P)).homology 1 :=
  HomologicalComplex.homologyMap (chainMap I1 I2 hc hI hI2 P) 1

/-- `homologyZero` is the homology map of `chainMap` in degree `0`. -/
theorem homologyZero_eq (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    homologyZero I1 I2 hc hI hI2 P =
      HomologicalComplex.homologyMap (chainMap I1 I2 hc hI hI2 P) 0 := by
  rfl

/-- `homologyOne` is the homology map of `chainMap` in degree `1`. -/
theorem homologyOne_eq (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    homologyOne I1 I2 hc hI hI2 P =
      HomologicalComplex.homologyMap (chainMap I1 I2 hc hI hI2 P) 1 := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one component of the canonical chain map,
`J1 / J1² ⊗_{B1} B2 → J2 / J2²`, is surjective, since `J2` is generated by
the image of `J1`. -/
theorem cotangentMap_surjective (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    Function.Surjective (chainMapOne I1 I2 hc hI hI2 P).hom := by
  let Q := Presentation.baseChange I1 I2 hc hI hI2 P
  let f := Presentation.toBaseChangeHom I1 I2 hc hI hI2 P
  have hs : Ideal.span (Set.range fun x : P.ker => f.toRingHom x.val) = Q.toExtension.ker := by
    change Ideal.span (Set.range fun x : P.ker =>
      Presentation.polynomialMap I1 I2 hc hI x) = Q.ker
    rw [Presentation.baseChange_ker]
    conv_rhs => rw [← Ideal.span_eq P.ker, Ideal.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hspan := Cotangent.span_eq_top_of_span_eq_ker
    (P := Q.toExtension) (fun x : P.ker => f.toRingHom x.val) hs
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  refine ⟨(1 : completedBaseChange A1 I2 B1) ⊗ₜ[B1] Cotangent.mk (P := P.toExtension) x, ?_⟩
  have h := congrArg (fun g => g (Cotangent.mk (P := P.toExtension) x))
    (((ModuleCat.extendRestrictScalarsAdj
      (algebraMap B1 (completedBaseChange A1 I2 B1))).homEquiv
        (ModuleCat.of B1 P.toExtension.Cotangent)
        (ModuleCat.of (completedBaseChange A1 I2 B1) Q.toExtension.Cotangent)).apply_symm_apply
      (ModuleCat.ofHom (Cotangent.map f)))
  exact h

/-- The completed base-change comparison is independent of a finite presentation
    up to homotopy equivalences forming a homotopy-commutative square. -/
theorem chainMap_presentation_independent (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ}
    (hc : 1 ≤ c) (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    {ι' : Type u} [Fintype ι']
    (P : Presentation A1 B1 I1 ι) (Q : Presentation A1 B1 I1 ι') :
    ∃ (e1 : HomotopyEquiv (scalarExtension I1 I2 P) (scalarExtension I1 I2 Q))
      (e2 : HomotopyEquiv
        (naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P))
        (naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 Q))),
      Nonempty (Homotopy (e1.hom ≫ chainMap I1 I2 hc hI hI2 Q)
        (chainMap I1 I2 hc hI hI2 P ≫ e2.hom)) := sorry

end BaseChange

set_option backward.isDefEq.respectTransparency false in
/-- The completed base-change comparison of finite completed polynomial
    presentations over Noetherian bases induces a bijection on degree-zero homology. -/
theorem homologyZero_bijective
    {A1 A2 B1 ι : Type u}
    [CommRing A1] [CommRing A2] [Algebra A1 A2] [CommRing B1] [Algebra A1 B1]
    [IsNoetherianRing A1] [IsNoetherianRing A2]
    (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    Function.Bijective (BaseChange.homologyZero I1 I2 hc hI hI2 P) := by
  let φ := (HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℕ) 0).map
    (BaseChange.chainMap I1 I2 hc hI hI2 P)
  haveI : Epi φ.τ₁ := by
    change Epi ((BaseChange.chainMap I1 I2 hc hI hI2 P).f ((ComplexShape.down ℕ).prev 0))
    rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
    exact (ModuleCat.epi_iff_surjective _).mpr
      (BaseChange.cotangentMap_surjective I1 I2 hc hI hI2 P)
  haveI : IsIso φ.τ₂ := (ConcreteCategory.isIso_iff_bijective _).mpr
    (BaseChange.chainMapZero_bijective I1 I2 P)
  haveI : Mono φ.τ₃ := by
    change Mono ((BaseChange.chainMap I1 I2 hc hI hI2 P).f ((ComplexShape.down ℕ).next 0))
    rw [(ComplexShape.down ℕ).next_eq_self' 0 (fun j => Nat.noConfusion)]
    exact (ModuleCat.mono_iff_injective _).mpr
      (BaseChange.chainMapZero_bijective I1 I2 P).injective
  haveI : IsIso (BaseChange.homologyZero I1 I2 hc hI hI2 P) :=
    inferInstanceAs (IsIso (ShortComplex.homologyMap φ))
  exact ConcreteCategory.bijective_of_isIso _

set_option backward.isDefEq.respectTransparency false in
/-- The completed base-change comparison of finite completed polynomial
    presentations over Noetherian bases induces a surjection on degree-one homology. -/
theorem homologyOne_surjective
    {A1 A2 B1 ι : Type u}
    [CommRing A1] [CommRing A2] [Algebra A1 A2] [CommRing B1] [Algebra A1 B1]
    [IsNoetherianRing A1] [IsNoetherianRing A2]
    (I1 : Ideal A1) (I2 : Ideal A2) {c : ℕ} (hc : 1 ≤ c)
    (hI : I1.map (algebraMap A1 A2) ^ c ≤ I2) (hI2 : I2.FG)
    [Algebra.TopologicallyFiniteType I1 B1] [Fintype ι]
    (P : Presentation A1 B1 I1 ι) :
    Function.Surjective (BaseChange.homologyOne I1 I2 hc hI hI2 P) := by
  let K := BaseChange.scalarExtension I1 I2 P
  let L := naiveCotangent I2 (Presentation.baseChange I1 I2 hc hI hI2 P)
  let φ := (HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℕ) 1).map
    (BaseChange.chainMap I1 I2 hc hI hI2 P)
  have hsurj : Function.Surjective φ.τ₂ :=
    BaseChange.cotangentMap_surjective I1 I2 hc hI hI2 P
  have hinj : Function.Injective φ.τ₃ := by
    change Function.Injective ((BaseChange.chainMap I1 I2 hc hI hI2 P).f
      ((ComplexShape.down ℕ).next 1))
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)]
    exact (BaseChange.chainMapZero_bijective I1 I2 P).injective
  haveI : Epi (ShortComplex.cyclesMap φ) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    obtain ⟨x, hx⟩ := hsurj ((L.sc 1).iCycles y)
    have hcycle : (K.sc 1).g x = 0 := by
      apply hinj
      have hcomm := congrArg (fun g => g x) φ.comm₂₃
      change (L.sc 1).g (φ.τ₂ x) = φ.τ₃ ((K.sc 1).g x) at hcomm
      rw [← hcomm, hx, map_zero]
      exact congrArg (fun g => g y) (L.sc 1).iCycles_g
    refine ⟨(K.sc 1).cyclesMk x hcycle, ?_⟩
    apply (ModuleCat.mono_iff_injective (L.sc 1).iCycles).mp inferInstance
    have hmap := congrArg (fun g => g ((K.sc 1).cyclesMk x hcycle))
      (ShortComplex.cyclesMap_i φ)
    change (L.sc 1).iCycles (ShortComplex.cyclesMap φ ((K.sc 1).cyclesMk x hcycle)) =
      φ.τ₂ ((K.sc 1).iCycles ((K.sc 1).cyclesMk x hcycle)) at hmap
    rw [hmap]
    have hi : (K.sc 1).iCycles ((K.sc 1).cyclesMk x hcycle) = x :=
      ShortComplex.i_cyclesMk (K.sc 1) x hcycle
    rw [hi]
    exact hx
  exact (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi (ShortComplex.homologyMap φ)))

end Algebra.NaiveCotangent.Adic
