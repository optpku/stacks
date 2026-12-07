module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.Dimension.Free
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousDerivations
public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.RingTheory.DualNumber.Derivation

@[expose] public section

open CategoryTheory Functor
open ArtinianLocalAlgCat
open TrivSqZeroExt
open scoped TensorProduct

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)

open GradedAlgebra

namespace FiniteProjectiveGradedAlgebraCat

/-- The projection from the residue slice of graded algebras to its Artinian local base. -/
abbrev deformationForget (P : FiniteProjectiveGradedAlgebra k) :=
  Over.forget (Fiber.fiberInclusion.obj (residueObj Λ P)) ⋙ forget

/-- `deformationForget Λ P` is the composite of the Over-forgetful functor with `forget`. -/
theorem deformationForget_eq (P : FiniteProjectiveGradedAlgebra k) :
    deformationForget Λ P =
      Over.forget (Fiber.fiberInclusion.obj (residueObj Λ P)) ⋙ forget := rfl

/-- The slice projection of the residue slice is a predeformation category. -/
instance instIsPredeformationCategory_deformationForget
    (P : FiniteProjectiveGradedAlgebra k) :
    IsPredeformationCategory (deformationForget Λ P) :=
  Functor.instIsPredeformationCategory_overForget forget (residueObj Λ P)

/-- Predeformation categories are cofibered in groupoids. -/
instance instIsFiberedInGroupoids_deformationForget_op
    (P : FiniteProjectiveGradedAlgebra k) :
    IsFibered.InGroupoids (deformationForget Λ P).op :=
  IsPredeformationCategory.isCofiberedInGroupoids

/-- The canonical `k[ε]`-algebra structure on `P[ε] = DualNumber P.carrier`. -/
def dualNumberRingHom (P : FiniteProjectiveGradedAlgebra k) :
    DualNumber k →+* DualNumber P.carrier := by
  let coefficients : DualNumber k → DualNumber P.carrier :=
    fun value ↦ ⟨algebraMap k P.carrier value.fst, algebraMap k P.carrier value.snd⟩
  have laws : coefficients 1 = 1 ∧
      (∀ left right, coefficients (left * right) = coefficients left * coefficients right) ∧
      coefficients 0 = 0 ∧
      (∀ left right, coefficients (left + right) = coefficients left + coefficients right) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext <;> simp [coefficients]
    · intro left right
      ext <;> simp [coefficients, TrivSqZeroExt.snd_mul, mul_comm]
    · ext <;> simp [coefficients]
    · intro left right
      ext <;> simp [coefficients]
  exact
    { toFun := coefficients
      map_one' := laws.1
      map_mul' := laws.2.1
      map_zero' := laws.2.2.1
      map_add' := laws.2.2.2 }

/-- `P[ε]` is a `k[ε]`-algebra via the coefficientwise algebra map. -/
instance instAlgebra_dualNumber (P : FiniteProjectiveGradedAlgebra k) :
    Algebra (dualNumber Λ k).carrier (DualNumber P.carrier) :=
  (dualNumberRingHom P).toAlgebra

/-- The degree-`d` piece of `P[ε]` is `P_d ⊕ ε P_d`. -/
def trivialDeformationGrading (P : FiniteProjectiveGradedAlgebra k) :
    ℕ → Submodule (dualNumber Λ k).carrier (DualNumber P.carrier) := by
  have laws : ∀ degree,
      (∀ left right : DualNumber P.carrier,
        (left.fst ∈ P.grading degree ∧ left.snd ∈ P.grading degree) →
        (right.fst ∈ P.grading degree ∧ right.snd ∈ P.grading degree) →
        (left + right).fst ∈ P.grading degree ∧ (left + right).snd ∈ P.grading degree) ∧
      ((0 : DualNumber P.carrier).fst ∈ P.grading degree ∧
        (0 : DualNumber P.carrier).snd ∈ P.grading degree) ∧
      (∀ scalar : (dualNumber Λ k).carrier, ∀ value : DualNumber P.carrier,
        (value.fst ∈ P.grading degree ∧ value.snd ∈ P.grading degree) →
        (scalar • value).fst ∈ P.grading degree ∧ (scalar • value).snd ∈ P.grading degree) := by
    intro degree
    refine ⟨?_, ?_, ?_⟩
    · intro left right hleft hright
      exact ⟨(P.grading degree).add_mem hleft.1 hright.1,
        (P.grading degree).add_mem hleft.2 hright.2⟩
    · exact ⟨(P.grading degree).zero_mem, (P.grading degree).zero_mem⟩
    · intro scalar value hvalue
      change (algebraMap k P.carrier scalar.fst * value.fst) ∈ P.grading degree ∧
        (algebraMap k P.carrier scalar.fst * value.snd +
          algebraMap k P.carrier scalar.snd * value.fst) ∈ P.grading degree
      simpa only [← Algebra.smul_def] using
        And.intro ((P.grading degree).smul_mem scalar.fst hvalue.1)
          ((P.grading degree).add_mem
            ((P.grading degree).smul_mem scalar.fst hvalue.2)
            ((P.grading degree).smul_mem scalar.snd hvalue.1))
  exact fun degree ↦
    { carrier := {value | value.fst ∈ P.grading degree ∧ value.snd ∈ P.grading degree}
      add_mem' := fun hleft hright ↦ (laws degree).1 _ _ hleft hright
      zero_mem' := (laws degree).2.1
      smul_mem' := (laws degree).2.2 }

/-- Inclusion of a homogeneous summand as the scalar part of `P[ε]`. -/
def gradingFstEmbed (P : FiniteProjectiveGradedAlgebra k) (d : ℕ) :
    P.grading d →+ trivialDeformationGrading Λ P d := by
  let inclusion : P.grading d → DualNumber P.carrier := fun value ↦ ⟨(value : P.carrier), 0⟩
  have laws : (∀ value, inclusion value ∈ trivialDeformationGrading Λ P d) ∧
      inclusion 0 = 0 ∧
      (∀ left right, inclusion (left + right) = inclusion left + inclusion right) := by
    refine ⟨?_, ?_, ?_⟩
    · intro value
      exact ⟨value.property, (P.grading d).zero_mem⟩
    · rfl
    · intro left right
      ext <;> simp [inclusion]
  exact
    { toFun := fun value ↦ ⟨inclusion value, laws.1 value⟩
      map_zero' := Subtype.ext laws.2.1
      map_add' := fun left right ↦ Subtype.ext (laws.2.2 left right) }

/-- Inclusion of a homogeneous summand as the `ε`-part of `P[ε]`. -/
def gradingSndEmbed (P : FiniteProjectiveGradedAlgebra k) (d : ℕ) :
    P.grading d →+ trivialDeformationGrading Λ P d := by
  let inclusion : P.grading d → DualNumber P.carrier := fun value ↦ ⟨0, (value : P.carrier)⟩
  have laws : (∀ value, inclusion value ∈ trivialDeformationGrading Λ P d) ∧
      inclusion 0 = 0 ∧
      (∀ left right, inclusion (left + right) = inclusion left + inclusion right) := by
    refine ⟨?_, ?_, ?_⟩
    · intro value
      exact ⟨(P.grading d).zero_mem, value.property⟩
    · rfl
    · intro left right
      ext <;> simp [inclusion]
  exact
    { toFun := fun value ↦ ⟨inclusion value, laws.1 value⟩
      map_zero' := Subtype.ext laws.2.1
      map_add' := fun left right ↦ Subtype.ext (laws.2.2 left right) }

/-- Decomposition of `P[ε]` into homogeneous pieces, induced by the decomposition of `P`. -/
def trivialDecompose (P : FiniteProjectiveGradedAlgebra k) :
    DualNumber P.carrier →+ DirectSum ℕ fun d ↦ trivialDeformationGrading Λ P d := by
  let decomposition : DualNumber P.carrier → DirectSum ℕ fun degree ↦ trivialDeformationGrading Λ P degree :=
    fun value ↦
      DirectSum.map (gradingFstEmbed Λ P) (DirectSum.decompose P.grading value.fst) +
        DirectSum.map (gradingSndEmbed Λ P) (DirectSum.decompose P.grading value.snd)
  have laws : decomposition 0 = 0 ∧
      (∀ left right, decomposition (left + right) = decomposition left + decomposition right) := by
    constructor
    · simp [decomposition]
    · intro left right
      simp only [decomposition, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        DirectSum.decompose_add, _root_.map_add]
      exact add_add_add_comm _ _ _ _
  exact { toFun := decomposition, map_zero' := laws.1, map_add' := laws.2 }

/-- The grading `P_d ⊕ ε P_d` makes `P[ε]` an internally graded `k[ε]`-algebra. -/
instance instGradedAlgebra_trivialDeformationGrading (P : FiniteProjectiveGradedAlgebra k) :
    GradedAlgebra (trivialDeformationGrading Λ P) := by
  have laws :
      (1 : DualNumber P.carrier) ∈ trivialDeformationGrading Λ P 0 ∧
      (∀ degree otherDegree, ∀ left right : DualNumber P.carrier,
        left ∈ trivialDeformationGrading Λ P degree →
        right ∈ trivialDeformationGrading Λ P otherDegree →
        left * right ∈ trivialDeformationGrading Λ P (degree + otherDegree)) ∧
      Function.LeftInverse (DirectSum.coeAddMonoidHom (trivialDeformationGrading Λ P))
        (trivialDecompose Λ P) ∧
      Function.RightInverse (DirectSum.coeAddMonoidHom (trivialDeformationGrading Λ P))
        (trivialDecompose Λ P) := by
    have sum_fst (z : DirectSum ℕ fun d ↦ P.grading d) :
        DirectSum.coeAddMonoidHom (trivialDeformationGrading Λ P)
            (DirectSum.map (gradingFstEmbed Λ P) z) =
          inl (DirectSum.coeAddMonoidHom P.grading z) := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of d z =>
        simp only [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add z w hz hw => simp only [_root_.map_add, hz, hw, inl_add]
    have sum_snd (z : DirectSum ℕ fun d ↦ P.grading d) :
        DirectSum.coeAddMonoidHom (trivialDeformationGrading Λ P)
            (DirectSum.map (gradingSndEmbed Λ P) z) =
          inr (DirectSum.coeAddMonoidHom P.grading z) := by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of d z =>
        simp only [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
        rfl
      | add z w hz hw => simp only [_root_.map_add, hz, hw, inr_add]
    have decompose_piece (d : ℕ) (z : trivialDeformationGrading Λ P d) :
        trivialDecompose Λ P z = DirectSum.of _ d z := by
      change DirectSum.map (gradingFstEmbed Λ P)
          (DirectSum.decompose P.grading z.val.fst) +
        DirectSum.map (gradingSndEmbed Λ P)
          (DirectSum.decompose P.grading z.val.snd) = _
      rw [DirectSum.decompose_of_mem P.grading z.property.1,
        DirectSum.decompose_of_mem P.grading z.property.2,
        DirectSum.map_of, DirectSum.map_of, ← _root_.map_add]
      congr 1
      apply Subtype.ext
      ext <;> simp [gradingFstEmbed, gradingSndEmbed]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨SetLike.GradedOne.one_mem, (P.grading 0).zero_mem⟩
    · intro degree otherDegree left right hleft hright
      exact ⟨SetLike.GradedMul.mul_mem hleft.1 hright.1,
        (P.grading (degree + otherDegree)).add_mem
          (SetLike.GradedMul.mul_mem hleft.1 hright.2)
          (SetLike.GradedMul.mul_mem hleft.2 hright.1)⟩
    · intro value
      change DirectSum.coeAddMonoidHom (trivialDeformationGrading Λ P)
        (DirectSum.map (gradingFstEmbed Λ P) (DirectSum.decompose P.grading value.fst) +
          DirectSum.map (gradingSndEmbed Λ P) (DirectSum.decompose P.grading value.snd)) = value
      rw [_root_.map_add, sum_fst, sum_snd]
      change inl ((DirectSum.decompose P.grading).symm
          (DirectSum.decompose P.grading value.fst)) +
        inr ((DirectSum.decompose P.grading).symm
          (DirectSum.decompose P.grading value.snd)) = value
      simpa only [Equiv.symm_apply_apply] using inl_fst_add_inr_snd_eq value
    · intro value
      induction value using DirectSum.induction_on with
      | zero => simp only [_root_.map_zero]
      | of d z => simpa using decompose_piece d z
      | add z w hz hw => simpa only [_root_.map_add, hz, hw]
  exact
    { one_mem := laws.1
      mul_mem := fun {degree otherDegree left right} hleft hright ↦
        laws.2.1 degree otherDegree left right hleft hright
      decompose' := trivialDecompose Λ P
      left_inv := laws.2.2.1
      right_inv := laws.2.2.2 }

/-- Each homogeneous piece of `P[ε]` is finite projective over `k[ε]`. -/
instance instIsFiniteProjective_trivialDeformationGrading
    (P : FiniteProjectiveGradedAlgebra k) :
    IsFiniteProjective (trivialDeformationGrading Λ P) := by
  classical
  have finite_projective (d : ℕ) :
      Module.Finite (dualNumber Λ k).carrier (trivialDeformationGrading Λ P d) ∧
      Module.Projective (dualNumber Λ k).carrier (trivialDeformationGrading Λ P d) := by
    let c := (Module.finBasis k (P.grading d)).equivFun
    let first : trivialDeformationGrading Λ P d → P.grading d :=
      fun z ↦ ⟨z.val.fst, z.property.1⟩
    let second : trivialDeformationGrading Λ P d → P.grading d :=
      fun z ↦ ⟨z.val.snd, z.property.2⟩
    have first_smul (scalar : (dualNumber Λ k).carrier) (z : trivialDeformationGrading Λ P d) :
        first (scalar • z) = scalar.fst • first z := by
      apply Subtype.ext
      change algebraMap k P.carrier scalar.fst * z.val.fst = scalar.fst • z.val.fst
      exact (Algebra.smul_def _ _).symm
    have second_smul (scalar : (dualNumber Λ k).carrier) (z : trivialDeformationGrading Λ P d) :
        second (scalar • z) = scalar.fst • second z + scalar.snd • first z := by
      apply Subtype.ext
      change algebraMap k P.carrier scalar.fst * z.val.snd +
        algebraMap k P.carrier scalar.snd * z.val.fst = _
      simp only [Submodule.coe_add, Submodule.coe_smul, first, second,
        Algebra.smul_def]
    let e : trivialDeformationGrading Λ P d ≃ₗ[(dualNumber Λ k).carrier]
        (Fin (Module.finrank k (P.grading d)) → (dualNumber Λ k).carrier) :=
      { toFun := fun z i ↦ ⟨c (first z) i, c (second z) i⟩
        invFun := fun f ↦
          ⟨⟨(c.symm (fun i ↦ (f i).fst)).val,
              (c.symm (fun i ↦ (f i).snd)).val⟩,
            (c.symm (fun i ↦ (f i).fst)).property,
            (c.symm (fun i ↦ (f i).snd)).property⟩
        left_inv := by
          intro z
          apply Subtype.ext
          apply TrivSqZeroExt.ext
          · change (c.symm (c (first z))).val = z.val.fst
            simp [first]
          · change (c.symm (c (second z))).val = z.val.snd
            simp [second]
        right_inv := by
          intro f
          funext i
          apply TrivSqZeroExt.ext
          · change c (c.symm (fun j ↦ (f j).fst)) i = (f i).fst
            simp
          · change c (c.symm (fun j ↦ (f j).snd)) i = (f i).snd
            simp
        map_add' := by
          intro z w
          funext i
          apply TrivSqZeroExt.ext
          · change c (first z + first w) i = c (first z) i + c (first w) i
            simp
          · change c (second z + second w) i = c (second z) i + c (second w) i
            simp
        map_smul' := by
          intro scalar z
          funext i
          apply TrivSqZeroExt.ext
          · change c (first (scalar • z)) i = scalar.fst * c (first z) i
            simp [first_smul]
          · change c (second (scalar • z)) i =
              scalar.fst * c (second z) i + scalar.snd * c (first z) i
            simp [second_smul] }
    exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
      Module.Projective.of_equiv e.symm⟩
  exact ⟨fun d ↦ (finite_projective d).1, fun d ↦ (finite_projective d).2⟩

/-- The trivial dual-number deformation `Q = P ⊗_k k[ε]`, realized as `P[ε]`. -/
def trivialDeformation (P : FiniteProjectiveGradedAlgebra k) :
    FiniteProjectiveGradedAlgebraCat Λ k :=
  of (dualNumber Λ k)
    (FiniteProjectiveGradedAlgebra.of (DualNumber P.carrier) (trivialDeformationGrading Λ P))

/-- The base of the trivial deformation is `k[ε]`. -/
theorem trivialDeformation_base (P : FiniteProjectiveGradedAlgebra k) :
    (trivialDeformation Λ P).base = dualNumber Λ k := rfl

/-- The underlying algebra of the trivial deformation is `DualNumber P.carrier`. -/
theorem trivialDeformation_carrier (P : FiniteProjectiveGradedAlgebra k) :
    (trivialDeformation Λ P).algebra.carrier = DualNumber P.carrier := rfl

/-- The projection `P[ε] → P`, `(a, b) ↦ a`, as a graded ring homomorphism. -/
def trivialDeformationProj (P : FiniteProjectiveGradedAlgebra k) :
    trivialDeformationGrading Λ P →+*ᵍ P.grading := by
  let hom := (fstHom k P.carrier P.carrier).toRingHom
  have preservation : ∀ degree value, value ∈ trivialDeformationGrading Λ P degree → hom value ∈ P.grading degree := by
    intro degree value hvalue
    exact hvalue.1
  exact { toRingHom := hom, map_mem := fun {degree value} hvalue ↦ preservation degree value hvalue }

/-- The inclusion `P → P[ε]`, `a ↦ (a, 0)`, as a graded ring homomorphism. -/
def trivialDeformationIncl (P : FiniteProjectiveGradedAlgebra k) :
    P.grading →+*ᵍ trivialDeformationGrading Λ P := by
  let hom := inlHom P.carrier P.carrier
  have preservation : ∀ degree value, value ∈ P.grading degree → hom value ∈ trivialDeformationGrading Λ P degree := by
    intro degree value hvalue
    exact ⟨hvalue, (P.grading degree).zero_mem⟩
  exact { toRingHom := hom, map_mem := fun {degree value} hvalue ↦ preservation degree value hvalue }

/-- The morphism `(k[ε], P[ε]) ⟶ (k, P)` over the coefficient projection `k[ε] ⟶ k`. -/
def trivialDeformationToResidue (P : FiniteProjectiveGradedAlgebra k) :
    trivialDeformation Λ P ⟶ ofResidue Λ P := by
  let base : (trivialDeformation Λ P).base ⟶ (ofResidue Λ P).base := ArtinianLocalAlgCat.dualNumberToResidue Λ k
  let graded : (trivialDeformation Λ P).algebra.grading →+*ᵍ (ofResidue Λ P).algebra.grading := trivialDeformationProj Λ P
  have laws : graded.toRingHom.comp (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier) =
      (algebraMap (ofResidue Λ P).base.carrier (ofResidue Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base) ∧
      ∀ compatibility : graded.toRingHom.comp (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier) =
        (algebraMap (ofResidue Λ P).base.carrier (ofResidue Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base),
        Function.Bijective (canonicalTensorMap (Q := trivialDeformation Λ P) (P := ofResidue Λ P) base graded compatibility) := by
    refine ⟨?_, ?_⟩
    · apply RingHom.ext
      intro x
      change algebraMap k P.carrier x.fst = algebraMap k P.carrier x.fst
      rfl
    · intro compatibility
      letI : Algebra (dualNumber Λ k).carrier k :=
        algebraAlong (Q := trivialDeformation Λ P) (P := ofResidue Λ P) base
      letI : Algebra (dualNumber Λ k).carrier (DualNumber P.carrier) := inferInstance
      letI : SMul (dualNumber Λ k).carrier (DualNumber P.carrier) :=
        inferInstance
      letI : Module (dualNumber Λ k).carrier (DualNumber P.carrier) := Algebra.toModule
      let eps : (dualNumber Λ k).carrier := DualNumber.eps
      let f : k ⊗[(dualNumber Λ k).carrier] DualNumber P.carrier →ₐ[k] P.carrier := by
        letI : Algebra (dualNumber Λ k).carrier P.carrier :=
          compAlgebraAlong (Q := trivialDeformation Λ P) (P := ofResidue Λ P) base
        letI : IsScalarTower (dualNumber Λ k).carrier k P.carrier :=
          IsScalarTower.of_algebraMap_eq' rfl
        exact AlgHom.liftEquiv (dualNumber Λ k).carrier k (DualNumber P.carrier) P.carrier
          { (trivialDeformationProj Λ P).toRingHom with
            commutes' := fun r ↦ RingHom.congr_fun compatibility r }
      change Function.Bijective f
      let i : P.carrier → k ⊗[(dualNumber Λ k).carrier] DualNumber P.carrier :=
        fun p ↦ 1 ⊗ₜ[(dualNumber Λ k).carrier] inl p
      have heps (a : k) (p : P.carrier) :
          a ⊗ₜ[(dualNumber Λ k).carrier] (inr p : DualNumber P.carrier) = 0 := by
        have hinr : (inr p : DualNumber P.carrier) =
            (eps : (dualNumber Λ k).carrier) • (inl p : DualNumber P.carrier) := by
          change inr p = dualNumberRingHom P eps * inl p
          ext <;> simp [dualNumberRingHom, eps]
        rw [hinr, ← TensorProduct.smul_tmul]
        have hz : (eps : (dualNumber Λ k).carrier) • a = 0 := by
          change (0 : k) * a = 0
          exact zero_mul a
        rw [hz, TensorProduct.zero_tmul]
      have hi : Function.LeftInverse i f := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp [i]
        | tmul a q =>
          change 1 ⊗ₜ[(dualNumber Λ k).carrier] inl (a • q.fst) =
            a ⊗ₜ[(dualNumber Λ k).carrier] q
          let scalar : (dualNumber Λ k).carrier := inl a
          have hsmul : scalar • (inl q.fst : DualNumber P.carrier) =
              inl (a • q.fst) := by
            change dualNumberRingHom P (inl a) * inl q.fst = inl (a • q.fst)
            ext <;> simp [dualNumberRingHom, Algebra.smul_def]
          rw [← hsmul, ← TensorProduct.smul_tmul]
          have ha : scalar • (1 : k) = a := by
            change a * 1 = a
            exact mul_one a
          rw [ha]
          conv_rhs => rw [← q.inl_fst_add_inr_snd_eq, TensorProduct.tmul_add, heps, add_zero]
        | add x y hx hy =>
          simpa [i, _root_.map_add, TensorProduct.tmul_add] using congrArg₂ (· + ·) hx hy
      have hr : Function.RightInverse i f := by
        intro p
        change (1 : k) • p = p
        exact one_smul k p
      exact ⟨hi.injective, hr.surjective⟩
  exact Hom.of base graded laws.1 (laws.2 laws.1)

/-- The morphism `(k, P) ⟶ (k[ε], P[ε])` over the inclusion `k ⟶ k[ε]`. -/
def residueToTrivialDeformation (P : FiniteProjectiveGradedAlgebra k) :
    ofResidue Λ P ⟶ trivialDeformation Λ P := by
  let base : (ofResidue Λ P).base ⟶ (trivialDeformation Λ P).base := ArtinianLocalAlgCat.residueToDualNumber Λ k
  let graded : (ofResidue Λ P).algebra.grading →+*ᵍ (trivialDeformation Λ P).algebra.grading := trivialDeformationIncl Λ P
  have laws : graded.toRingHom.comp (algebraMap (ofResidue Λ P).base.carrier (ofResidue Λ P).algebra.carrier) =
      (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base) ∧
      ∀ compatibility : graded.toRingHom.comp (algebraMap (ofResidue Λ P).base.carrier (ofResidue Λ P).algebra.carrier) =
        (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base),
        Function.Bijective (canonicalTensorMap (Q := ofResidue Λ P) (P := trivialDeformation Λ P) base graded compatibility) := sorry
  exact Hom.of base graded laws.1 (laws.2 laws.1)

/-- The trivial deformation as an object of the residue-fibre slice the residue slice. -/
def trivialDeformationOver (P : FiniteProjectiveGradedAlgebra k) :
    Over (Fiber.fiberInclusion.obj (residueObj Λ P)) :=
  Over.mk (trivialDeformationToResidue Λ P)

/-- The identity object of the residue slice, lying over the residue field. -/
def deformationResidueOver (P : FiniteProjectiveGradedAlgebra k) :
    Over (Fiber.fiberInclusion.obj (residueObj Λ P)) :=
  Over.mk (𝟙 (Fiber.fiberInclusion.obj (residueObj Λ P)))

/-- The trivial deformation in the dual-number fibre of `deformationForget`. -/
def trivialDeformationFiber (P : FiniteProjectiveGradedAlgebra k) :
    (deformationForget Λ P).Fiber (dualNumber Λ k) :=
  Fiber.mk
    (rfl : (deformationForget Λ P).obj (trivialDeformationOver Λ P) = dualNumber Λ k)

/-- The identity object of the residue slice in the residue fibre of `deformationForget`. -/
def deformationResidueFiber (P : FiniteProjectiveGradedAlgebra k) :
    (deformationForget Λ P).Fiber (residue Λ k) :=
  Fiber.mk
    (rfl : (deformationForget Λ P).obj (deformationResidueOver Λ P) = residue Λ k)

/-- `id + ε D` as a graded endomorphism of `P[ε]`. The map preserves the grading
`P_d ⊕ ε P_d` precisely when `D` is homogeneous of degree 0. -/
def idAddEpsilonGradedHom (P : FiniteProjectiveGradedAlgebra k)
    (D : homogeneousDerivations P.grading) :
    trivialDeformationGrading Λ P →+*ᵍ trivialDeformationGrading Λ P := by
  let hom := (DualNumber.autOfDerivation D.val).toRingHom
  have preservation : ∀ degree value, value ∈ trivialDeformationGrading Λ P degree → hom value ∈ trivialDeformationGrading Λ P degree := by
    intro degree value hvalue
    change (DualNumber.autOfDerivation D.val value).fst ∈ P.grading degree ∧
      (DualNumber.autOfDerivation D.val value).snd ∈ P.grading degree
    rw [DualNumber.autOfDerivation_apply]
    simpa using And.intro hvalue.1
      ((P.grading degree).add_mem hvalue.2 (D.property degree value.fst hvalue.1))
  exact { toRingHom := hom, map_mem := fun {degree value} hvalue ↦ preservation degree value hvalue }

/-- `id + ε D` as an endomorphism of the trivial deformation in the graded-algebra category. -/
def idAddEpsilonHom (P : FiniteProjectiveGradedAlgebra k)
    (D : homogeneousDerivations P.grading) :
    trivialDeformation Λ P ⟶ trivialDeformation Λ P := by
  let base : (trivialDeformation Λ P).base ⟶ (trivialDeformation Λ P).base := 𝟙 (dualNumber Λ k)
  let graded : (trivialDeformation Λ P).algebra.grading →+*ᵍ (trivialDeformation Λ P).algebra.grading := idAddEpsilonGradedHom Λ P D
  have laws : graded.toRingHom.comp (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier) =
      (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base) ∧
      ∀ compatibility : graded.toRingHom.comp (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier) =
        (algebraMap (trivialDeformation Λ P).base.carrier (trivialDeformation Λ P).algebra.carrier).comp (ArtinianLocalAlgCat.Hom.toRingHom base),
        Function.Bijective (canonicalTensorMap (Q := trivialDeformation Λ P) (P := trivialDeformation Λ P) base graded compatibility) := sorry
  exact Hom.of base graded laws.1 (laws.2 laws.1)

/-- Equality of base and graded maps determines a graded-algebra morphism. -/
theorem infinitesimal_hom_ext {Q P : FiniteProjectiveGradedAlgebraCat Λ k}
    {f g : Q ⟶ P} (hbase : f.baseHom = g.baseHom)
    (hgraded : f.gradedHom = g.gradedHom) : f = g := by
  rcases f with ⟨fb, fg, fc, fi⟩
  rcases g with ⟨gb, gg, gc, gi⟩
  change fb = gb at hbase
  cases hbase
  change fg = gg at hgraded
  cases hgraded
  rfl

/-- `id + ε D` as an automorphism of the trivial deformation in the dual-number fibre of
the residue slice, associated to a homogeneous degree-zero derivation. -/
def idAddEpsilon (P : FiniteProjectiveGradedAlgebra k)
    (D : homogeneousDerivations P.grading) :
    Aut (trivialDeformationFiber Λ P) := by
  let forward := idAddEpsilonHom Λ P D
  let backward := idAddEpsilonHom Λ P (-D)
  have laws :
      forward ≫ trivialDeformationToResidue Λ P = trivialDeformationToResidue Λ P ∧
      backward ≫ trivialDeformationToResidue Λ P = trivialDeformationToResidue Λ P ∧
      forward.baseHom = 𝟙 (dualNumber Λ k) ∧
      backward.baseHom = 𝟙 (dualNumber Λ k) ∧
      forward ≫ backward = 𝟙 (trivialDeformation Λ P) ∧
      backward ≫ forward = 𝟙 (trivialDeformation Λ P) := by
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
    · apply infinitesimal_hom_ext
      · change (𝟙 (dualNumber Λ k)) ≫ _ = _
        simp
      · apply GradedRingHom.ext
        intro value
        change (DualNumber.autOfDerivation D.val value).fst = value.fst
        simp [DualNumber.autOfDerivation_apply]
    · apply infinitesimal_hom_ext
      · change (𝟙 (dualNumber Λ k)) ≫ _ = _
        simp
      · apply GradedRingHom.ext
        intro value
        change (DualNumber.autOfDerivation (-D.val) value).fst = value.fst
        simp [DualNumber.autOfDerivation_apply]
    · apply infinitesimal_hom_ext
      · change (𝟙 (dualNumber Λ k)) ≫ (𝟙 (dualNumber Λ k)) = _
        rw [Category.id_comp]
        rfl
      · apply GradedRingHom.ext
        intro value
        change DualNumber.autOfDerivation (-D.val)
          (DualNumber.autOfDerivation D.val value) = value
        ext <;> simp [DualNumber.autOfDerivation_apply, add_assoc]
    · apply infinitesimal_hom_ext
      · change (𝟙 (dualNumber Λ k)) ≫ (𝟙 (dualNumber Λ k)) = _
        rw [Category.id_comp]
        rfl
      · apply GradedRingHom.ext
        intro value
        change DualNumber.autOfDerivation D.val
          (DualNumber.autOfDerivation (-D.val) value) = value
        ext <;> simp [DualNumber.autOfDerivation_apply, add_assoc]
  exact
    { hom := ⟨Over.homMk forward laws.1, by
        apply IsHomLift.of_fac (ha := rfl) (hb := rfl)
        change 𝟙 (dualNumber Λ k) = forward.baseHom
        exact laws.2.2.1.symm⟩
      inv := ⟨Over.homMk backward laws.2.1, by
        apply IsHomLift.of_fac (ha := rfl) (hb := rfl)
        change 𝟙 (dualNumber Λ k) = backward.baseHom
        exact laws.2.2.2.1.symm⟩
      hom_inv_id := by
        apply Subtype.ext
        apply Over.OverMorphism.ext
        exact laws.2.2.2.2.1
      inv_hom_id := by
        apply Subtype.ext
        apply Over.OverMorphism.ext
        exact laws.2.2.2.2.2 }

/-- The comparison `γ = id + ε D` is a monoid homomorphism from homogeneous derivations
to fibre automorphisms of `P[ε]`. -/
theorem idAddEpsilon_map_add (P : FiniteProjectiveGradedAlgebra k)
    (D E : homogeneousDerivations P.grading) :
    idAddEpsilon Λ P (D + E) = idAddEpsilon Λ P D * idAddEpsilon Λ P E := by
  apply Iso.ext
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply infinitesimal_hom_ext
  · change 𝟙 (dualNumber Λ k) = (𝟙 (dualNumber Λ k)) ≫ (𝟙 (dualNumber Λ k))
    simp
  · apply GradedRingHom.ext
    intro value
    change DualNumber.autOfDerivation (D.val + E.val) value =
      DualNumber.autOfDerivation D.val (DualNumber.autOfDerivation E.val value)
    exact (AlgHom.congr_fun (DualNumber.autOfDerivation_comp D.val E.val) value).symm

/-- Every automorphism of the trivial graded deformation over the dual numbers is uniquely
induced by a degree-preserving derivation. -/
theorem inf_bijective_homogeneousDerivations (P : FiniteProjectiveGradedAlgebra k) :
    Function.Bijective (idAddEpsilon Λ P) := sorry


end FiniteProjectiveGradedAlgebraCat
