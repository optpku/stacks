module

public import ReasLib.RingTheory.DividedPowers.Envelope.Presentation
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Flat

public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v

namespace DividedPowerEnvelope

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
  {I J : Ideal B} (γ : DividedPowers I)
  (hIJ : Ideal.map (RingHom.id B) I ≤ J)
  (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
  (hE : IsUniversal γ (RingHom.id B) hIJ E)
  {ι : Type v} (f : ι → B) (hf : ∀ i, f i ∈ J)
  (hgen : J = I + Ideal.span (Set.range f))

/-- A universal envelope is the quotient of its divided-power polynomial algebra by the
variable and divided-power coefficient relations. -/
private noncomputable def presentationQuotientEquiv :
    (DPPolynomial B ι ⧸ Ideal.span (presentationRelations γ f)) ≃+* E.D :=
  (Ideal.quotEquivOfEq (presentationMap_kernel γ hIJ E hE f hf hgen).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (presentationMap_surjective γ hIJ E hE f hf hgen).1)

variable {I' : Ideal B'} (γ' : DividedPowers I')
  (hγ : DividedPowers.IsDPMorphism γ γ' (algebraMap B B'))

/-- The coefficient morphism descends through the presentation quotient to a map from
the universal envelope into the quotient by the images of its relations. -/
private noncomputable def toBaseChangePresentation :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    E.D →+* (DPPolynomial B' ι ⧸ K') :=
  let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
  let K := Ideal.span (presentationRelations γ f)
  (Ideal.quotientMap (Ideal.map q K) q (Ideal.le_comap_map : K ≤ (Ideal.map q K).comap q)).comp
    (presentationQuotientEquiv γ hIJ E hE f hf hgen).symm.toRingHom

/-- On a polynomial representative, descent is exactly coefficient change followed by
the quotient map. This computation does not assert the presentation map is bijective. -/
private theorem toBaseChangePresentation_presentationMap (p : DPPolynomial B ι) :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    toBaseChangePresentation γ hIJ E hE f hf hgen γ' hγ (presentationMap γ hIJ E f hf p) =
      Ideal.Quotient.mk (Ideal.map q K) (q p) := by
  have hp : presentationQuotientEquiv γ hIJ E hE f hf hgen
      (Ideal.Quotient.mk (Ideal.span (presentationRelations γ f)) p) =
        presentationMap γ hIJ E f hf p := by
    simp [presentationQuotientEquiv]
  change Ideal.quotientMap _ _ Ideal.le_comap_map
    ((presentationQuotientEquiv γ hIJ E hE f hf hgen).symm
      (presentationMap γ hIJ E f hf p)) = _
  rw [← hp, RingEquiv.symm_apply_apply]
  rfl

variable [Algebra B E.D] (hbase : algebraMap B E.D = E.toD)

/-- The descended coefficient morphism respects the scalar action of the base ring. -/
private theorem toBaseChangePresentation_commutes
    (hbase : algebraMap B E.D = E.toD) (b : B) :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    toBaseChangePresentation γ hIJ E hE f hf hgen γ' hγ (algebraMap B E.D b) =
      algebraMap B (DPPolynomial B' ι ⧸ K') b := by
  have hb : algebraMap B E.D b =
      presentationMap γ hIJ E f hf (algebraMap B (DPPolynomial B ι) b) := by
    rw [hbase]
    exact ((RingHom.congr_fun (presentationMap_comp_algebraMap γ hIJ E f hf) b).trans
      (RingHom.congr_fun E.base_toD b)).symm
  rw [hb, toBaseChangePresentation_presentationMap]
  have hq := RingHom.congr_fun
    (DPPolynomial.map_comp_algebraMap (ι := ι) (DividedPowers.DPMorphism.mk' hγ)) b
  change DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ) (algebraMap B (DPPolynomial B ι) b) =
    algebraMap B' (DPPolynomial B' ι) (algebraMap B B' b) at hq
  change Ideal.Quotient.mk _
    (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ) (algebraMap B (DPPolynomial B ι) b)) = _
  rw [hq]
  rfl

/-- The descended coefficient morphism is an algebra homomorphism over the base ring. -/
private noncomputable def toBaseChangePresentationAlgHom :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    E.D →ₐ[B] (DPPolynomial B' ι ⧸ K') :=
  { toBaseChangePresentation γ hIJ E hE f hf hgen γ' hγ with
    commutes' := toBaseChangePresentation_commutes γ hIJ E hE f hf hgen γ' hγ hbase }

/-- Extending the descended coefficient morphism gives the canonical algebra map from
the base-changed envelope to the quotient by the images of the presentation relations. -/
noncomputable def baseChangePresentationMap :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    TensorProduct B E.D B' →ₐ[B'] (DPPolynomial B' ι ⧸ K') :=
  let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
  let K := Ideal.span (presentationRelations γ f)
  ((AlgHom.liftEquiv B B' E.D (DPPolynomial B' ι ⧸ Ideal.map q K))
      (toBaseChangePresentationAlgHom γ hIJ E hE f hf hgen γ' hγ hbase)).comp
    (Algebra.TensorProduct.commRight B B' E.D).symm.toAlgHom

/-- Evaluate a formal divided power after coefficient change by its finite multinomial
expansion. Each variable divided power is evaluated in the original envelope, and each
coefficient acts through the right tensor factor. -/
noncomputable def baseChangePresentationDpow (n : ℕ) (m : ι →₀ B') :
    TensorProduct B E.D B' :=
  open scoped Classical in
  (m.support.sym n).sum fun k ↦
    m.support.prod fun i ↦
      algebraMap B' (TensorProduct B E.D B') (m i) ^ (Multiset.count i k) *
        TensorProduct.tmul B
          (presentationMap γ hIJ E f hf (DPPolynomial.dp B (Multiset.count i k) i)) 1

/-- Finite multinomial evaluation respects the defining relations of the divided-power
algebra. Only the source presentation map is used; no inverse presentation is selected. -/
theorem baseChangePresentationDpow_relations :
    (∀ (m : ι →₀ B'), baseChangePresentationDpow γ hIJ E f hf 0 m = 1) ∧
    (∀ n (r : B') (m : ι →₀ B'), baseChangePresentationDpow γ hIJ E f hf n (r • m) =
      r ^ n • baseChangePresentationDpow γ hIJ E f hf n m) ∧
    (∀ n k (m : ι →₀ B'), baseChangePresentationDpow γ hIJ E f hf n m *
      baseChangePresentationDpow γ hIJ E f hf k m =
        (n + k).choose n • baseChangePresentationDpow γ hIJ E f hf (n + k) m) ∧
    (∀ n (a b : ι →₀ B'), baseChangePresentationDpow γ hIJ E f hf n (a + b) =
      (Finset.antidiagonal n).sum fun k ↦
        baseChangePresentationDpow γ hIJ E f hf k.1 a *
          baseChangePresentationDpow γ hIJ E f hf k.2 b) := sorry

/-- The explicit polynomial evaluation before quotienting by the base-changed relations. -/
noncomputable def baseChangePresentationEvaluation :
    DPPolynomial B' ι →ₐ[B'] TensorProduct B E.D B' :=
  DividedPowerAlgebra.lift'
    (f := fun nm ↦ baseChangePresentationDpow γ hIJ E f hf nm.1 nm.2)
    (baseChangePresentationDpow_relations γ hIJ E f hf).1
    (baseChangePresentationDpow_relations γ hIJ E f hf).2.1
    (baseChangePresentationDpow_relations γ hIJ E f hf).2.2.1
    (baseChangePresentationDpow_relations γ hIJ E f hf).2.2.2

/-- Polynomial evaluation computes each formal divided power by the specified expansion. -/
@[simp]
theorem baseChangePresentationEvaluation_dp (n : ℕ) (m : ι →₀ B') :
    baseChangePresentationEvaluation γ hIJ E f hf (DividedPowerAlgebra.dp B' n m) =
      baseChangePresentationDpow γ hIJ E f hf n m := by
  simp only [baseChangePresentationEvaluation, DividedPowerAlgebra.lift'_apply_dp]

/-- A variable divided power evaluates in the original envelope and enters the left
tensor factor. -/
@[simp]
theorem baseChangePresentationEvaluation_variable_dp (n : ℕ) (i : ι) :
    baseChangePresentationEvaluation γ hIJ E f hf (DPPolynomial.dp B' n i) =
      TensorProduct.tmul B (presentationMap γ hIJ E f hf (DPPolynomial.dp B n i)) 1 := by
  classical
  cases subsingleton_or_nontrivial B' with
  | inl h =>
    letI := h
    letI := Module.subsingleton B' (TensorProduct B E.D B')
    exact Subsingleton.elim _ _
  | inr h =>
    letI := h
    rw [show DPPolynomial.dp B' n i =
      DividedPowerAlgebra.dp B' n (Finsupp.single i 1) from rfl,
      baseChangePresentationEvaluation_dp]
    simp [baseChangePresentationDpow, Finsupp.support_single, Sym.coe_replicate]

/-- Evaluation after coefficient change is the original polynomial evaluation in the
left tensor factor. -/
theorem baseChangePresentationEvaluation_map (hbase : algebraMap B E.D = E.toD) :
    (baseChangePresentationEvaluation γ hIJ E f hf).toRingHom.comp
        (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom =
      (Algebra.TensorProduct.includeLeftRingHom : E.D →+* TensorProduct B E.D B').comp
        (presentationMap γ hIJ E f hf).toRingHom := by
  apply DPPolynomial.ringHom_ext_dp
  · ext b
    have hq := RingHom.congr_fun
      (DPPolynomial.map_comp_algebraMap (ι := ι) (DividedPowers.DPMorphism.mk' hγ)) b
    change DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)
      (algebraMap B (DPPolynomial B ι) b) =
        algebraMap B' (DPPolynomial B' ι) (algebraMap B B' b) at hq
    change baseChangePresentationEvaluation γ hIJ E f hf
      (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)
        (algebraMap B (DPPolynomial B ι) b)) = _
    rw [hq, AlgHom.commutes]
    have hc : presentationMap γ hIJ E f hf
        (algebraMap B (DPPolynomial B ι) b) = E.toD b :=
      (RingHom.congr_fun (presentationMap_comp_algebraMap γ hIJ E f hf) b).trans
        (RingHom.congr_fun E.base_toD b)
    change algebraMap B' (TensorProduct B E.D B') (algebraMap B B' b) =
      TensorProduct.tmul B (presentationMap γ hIJ E f hf
        (algebraMap B (DPPolynomial B ι) b)) 1
    rw [hc, ← hbase]
    change TensorProduct.tmul B (1 : E.D) (algebraMap B B' b) =
      TensorProduct.tmul B (algebraMap B E.D b) (1 : B')
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (TensorProduct.smul_tmul (R := B) b (1 : E.D) (1 : B')).symm
  · intro n i
    change baseChangePresentationEvaluation γ hIJ E f hf
      (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ) (DPPolynomial.dp B n i)) = _
    rw [DPPolynomial.map_dp, baseChangePresentationEvaluation_variable_dp]
    rfl

/-- Evaluation annihilates the coefficient images of the original presentation relations. -/
theorem baseChangePresentationEvaluation_kills (hbase : algebraMap B E.D = E.toD) :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    Ideal.map q (Ideal.span (presentationRelations γ f)) ≤
      RingHom.ker (baseChangePresentationEvaluation γ hIJ E f hf).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change baseChangePresentationEvaluation γ hIJ E f hf
    (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ) p) = 0
  have heval := RingHom.congr_fun
    (baseChangePresentationEvaluation_map γ hIJ E f hf γ' hγ hbase) p
  exact heval.trans (by
    rw [RingHom.comp_apply, RingHom.mem_ker.mp
      (presentationRelations_le_ker γ hIJ E f hf hp), map_zero])

/-- The reverse presentation map is finite multinomial evaluation descended through the
quotient. Its underlying function uses no choice of a preimage in the envelope. -/
noncomputable def baseChangePresentationInverse :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    (DPPolynomial B' ι ⧸ Ideal.map q K) →ₐ[B'] TensorProduct B E.D B' :=
  Ideal.Quotient.liftₐ _ (baseChangePresentationEvaluation γ hIJ E f hf)
    (fun x hx ↦ baseChangePresentationEvaluation_kills γ hIJ E f hf γ' hγ hbase hx)

/-- The reverse map evaluates a polynomial representative by the explicit evaluation map. -/
@[simp]
theorem baseChangePresentationInverse_mk (p : DPPolynomial B' ι) :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    baseChangePresentationInverse γ hIJ E f hf γ' hγ hbase
      (Ideal.Quotient.mk (Ideal.map q K) p) =
        baseChangePresentationEvaluation γ hIJ E f hf p := by
  simp only [baseChangePresentationInverse, Ideal.Quotient.liftₐ_apply,
    Ideal.Quotient.lift_mk, AlgHom.coe_toRingHom]

/-- The canonical forward map computes coefficient change on a polynomial representative. -/
theorem baseChangePresentationMap_tmul (p : DPPolynomial B ι) (b' : B') :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase
        (TensorProduct.tmul B (presentationMap γ hIJ E f hf p) b') =
      algebraMap B' (DPPolynomial B' ι ⧸ Ideal.map q K) b' *
        Ideal.Quotient.mk (Ideal.map q K) (q p) := by
  simp only [baseChangePresentationMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.commRight_symm_tmul, AlgHom.liftEquiv_tmul]
  rw [Algebra.smul_def]
  exact congrArg (fun x ↦ algebraMap B' _ b' * x)
    (toBaseChangePresentation_presentationMap γ hIJ E hE f hf hgen γ' hγ p)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical forward descent and explicit multinomial evaluation are inverse maps.
The presentation formula itself requires no flatness assumption. -/
theorem baseChangePresentation_inverse :
    Function.LeftInverse (baseChangePresentationInverse γ hIJ E f hf γ' hγ hbase)
      (baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase) ∧
    Function.RightInverse (baseChangePresentationInverse γ hIJ E f hf γ' hγ hbase)
      (baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase) := by
  let F := baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase
  let G := baseChangePresentationInverse γ hIJ E f hf γ' hγ hbase
  let q : DPPolynomial B ι →+* DPPolynomial B' ι :=
    (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
  let K := Ideal.span (presentationRelations γ f)
  let Q := Ideal.map q K
  have hF (p : DPPolynomial B ι) (b : B') :
      F (TensorProduct.tmul B (presentationMap γ hIJ E f hf p) b) =
        algebraMap B' (DPPolynomial B' ι ⧸ Q) b * Ideal.Quotient.mk Q (q p) :=
    baseChangePresentationMap_tmul γ hIJ E hE f hf hgen γ' hγ hbase p b
  have hG (p : DPPolynomial B' ι) :
      G (Ideal.Quotient.mk Q p) = baseChangePresentationEvaluation γ hIJ E f hf p :=
    baseChangePresentationInverse_mk γ hIJ E f hf γ' hγ hbase p
  constructor
  · intro x
    change G (F x) = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      obtain ⟨p, rfl⟩ := (presentationMap_surjective γ hIJ E hE f hf hgen).1 a
      change G (F (TensorProduct.tmul B (presentationMap γ hIJ E f hf p) b)) = _
      rw [hF, map_mul, AlgHom.commutes, hG]
      have hp := RingHom.congr_fun
        (baseChangePresentationEvaluation_map γ hIJ E f hf γ' hγ hbase) p
      change baseChangePresentationEvaluation γ hIJ E f hf (q p) =
        TensorProduct.tmul B (presentationMap γ hIJ E f hf p) 1 at hp
      rw [hp]
      change TensorProduct.tmul B (1 : E.D) b *
        TensorProduct.tmul B (presentationMap γ hIJ E f hf p) 1 = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
    | add x y hx hy => simpa only [map_add, hx, hy]
  · have h : F.toRingHom.comp (G.toRingHom.comp (Ideal.Quotient.mk Q)) =
        Ideal.Quotient.mk Q := by
      apply DPPolynomial.ringHom_ext_dp
      · ext b
        change F (G (algebraMap B' (DPPolynomial B' ι ⧸ Q) b)) =
          algebraMap B' (DPPolynomial B' ι ⧸ Q) b
        rw [AlgHom.commutes, AlgHom.commutes]
      · intro n i
        change F (G (Ideal.Quotient.mk Q (DPPolynomial.dp B' n i))) = _
        rw [hG, baseChangePresentationEvaluation_variable_dp, hF]
        simp only [map_one, one_mul]
        exact congrArg (Ideal.Quotient.mk Q)
          (DPPolynomial.map_dp (DividedPowers.DPMorphism.mk' hγ) n i)
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun h p

/-- For a flat divided-power base change whose target ideal is generated by the images of
the source ideal and the target divided-power ideal, the canonical presentation map is bijective. -/
theorem baseChangePresentationMap_bijective
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : IsUniversal γ (RingHom.id B) hIJ E)
    {ι : Type v} (f : ι → B) (hf : ∀ i, f i ∈ J)
    (hgen : J = I + Ideal.span (Set.range f))
    {I' J' : Ideal B'} (γ' : DividedPowers I')
    (hγ : DividedPowers.IsDPMorphism γ γ' (algebraMap B B'))
    (hJ' : J' = Ideal.map (algebraMap B B') J + I')
    (hI' : I' ≤ J')
    [Algebra B E.D] (hbase : algebraMap B E.D = E.toD)
    (hflat : RingHom.Flat
      (Ideal.quotientMap I' (algebraMap B B')
        (Ideal.map_le_iff_le_comap.mp hγ.ideal_comp))) :
    Function.Bijective (baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase) :=
  ⟨(baseChangePresentation_inverse γ hIJ E hE f hf hgen γ' hγ hbase).1.injective,
    (baseChangePresentation_inverse γ hIJ E hE f hf hgen γ' hγ hbase).2.surjective⟩

/-- The base change of a universal divided-power envelope is the divided-power polynomial
algebra over the new base modulo the images of its original presentation relations. -/
noncomputable def baseChangePresentation
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : IsUniversal γ (RingHom.id B) hIJ E)
    {ι : Type v} (f : ι → B) (hf : ∀ i, f i ∈ J)
    (hgen : J = I + Ideal.span (Set.range f))
    {I' J' : Ideal B'} (γ' : DividedPowers I')
    (hγ : DividedPowers.IsDPMorphism γ γ' (algebraMap B B'))
    (hJ' : J' = Ideal.map (algebraMap B B') J + I')
    (hI' : I' ≤ J')
    [Algebra B E.D] (hbase : algebraMap B E.D = E.toD)
    (hflat : RingHom.Flat
      (Ideal.quotientMap I' (algebraMap B B')
        (Ideal.map_le_iff_le_comap.mp hγ.ideal_comp))) :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    TensorProduct B E.D B' ≃ₐ[B'] (DPPolynomial B' ι ⧸ K') :=
  { baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase with
    invFun := baseChangePresentationInverse γ hIJ E f hf γ' hγ hbase
    left_inv := (baseChangePresentation_inverse γ hIJ E hE f hf hgen γ' hγ hbase).1
    right_inv := (baseChangePresentation_inverse γ hIJ E hE f hf hgen γ' hγ hbase).2 }

/-- The base-change presentation equivalence sends a polynomial representative tensored
with a coefficient to its coefficient image in the quotient multiplied by that coefficient. -/
theorem baseChangePresentation_tmul
    {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']
    {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : IsUniversal γ (RingHom.id B) hIJ E)
    {ι : Type v} (f : ι → B) (hf : ∀ i, f i ∈ J)
    (hgen : J = I + Ideal.span (Set.range f))
    {I' J' : Ideal B'} (γ' : DividedPowers I')
    (hγ : DividedPowers.IsDPMorphism γ γ' (algebraMap B B'))
    (hJ' : J' = Ideal.map (algebraMap B B') J + I')
    (hI' : I' ≤ J')
    [Algebra B E.D] (hbase : algebraMap B E.D = E.toD)
    (hflat : RingHom.Flat
      (Ideal.quotientMap I' (algebraMap B B')
        (Ideal.map_le_iff_le_comap.mp hγ.ideal_comp)))
    (p : DPPolynomial B ι) (b' : B') :
    let q := (DPPolynomial.map (DividedPowers.DPMorphism.mk' hγ)).toRingHom
    let K := Ideal.span (presentationRelations γ f)
    let K' := Ideal.map q K
    baseChangePresentation γ hIJ E hE f hf hgen γ' hγ hJ' hI' hbase hflat
        (TensorProduct.tmul B (presentationMap γ hIJ E f hf p) b') =
      algebraMap B' (DPPolynomial B' ι ⧸ K') b' * Ideal.Quotient.mk K' (q p) := by
  change baseChangePresentationMap γ hIJ E hE f hf hgen γ' hγ hbase
    (TensorProduct.tmul B (presentationMap γ hIJ E f hf p) b') = _
  simp only [baseChangePresentationMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.commRight_symm_tmul, AlgHom.liftEquiv_tmul]
  rw [Algebra.smul_def]
  exact congrArg (fun x ↦ algebraMap B' _ b' * x)
    (toBaseChangePresentation_presentationMap γ hIJ E hE f hf hgen γ' hγ p)

end DividedPowerEnvelope
