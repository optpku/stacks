module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.AdicAlgebraSystem

/-!
# Base change of adic inverse systems of algebras

Given `φ : A₁ →+* A₂` and ideals `Iᵢ` with `Ideal.map φ (I₁ ^ c) ≤ I₂` for some
`c ≥ 1`, this file constructs the functor `C₁ ⥤ C₂` sending a finite-type adic
inverse system `(B n)` over `A₁ ⧸ I₁ ^ n` to the reindexed tensors
`B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PNatInverseSystem
open scoped TensorProduct

noncomputable section

universe u

namespace AdicAlgebraSystem

/-- Reindex a positive stage `n` by a factor `c ≥ 1`. -/
def stretchIndex {c : ℕ} (hc : 1 ≤ c) (n : ℕ+) : ℕ+ :=
  ⟨c * (n : ℕ), Nat.mul_pos (Nat.succ_le_iff.mp hc) n.pos⟩

/-- The underlying natural number of `stretchIndex hc n` is `c * n`. -/
theorem stretchIndex_coe {c : ℕ} (hc : 1 ≤ c) (n : ℕ+) :
    (stretchIndex hc n : ℕ) = c * (n : ℕ) := rfl

/-- Stretching positive indices is monotone. -/
theorem stretchIndex_mono {c : ℕ} (hc : 1 ≤ c) {m n : ℕ+} (hmn : m ≤ n) :
    stretchIndex hc m ≤ stretchIndex hc n := Nat.mul_le_mul_left c hmn

/-- A morphism `i ⟶ j` in `OrderDual ℕ+` has `ofDual j ≤ ofDual i`. -/
theorem ofDual_le_of_hom {i j : OrderDual ℕ+} (f : i ⟶ j) :
    OrderDual.ofDual j ≤ OrderDual.ofDual i := leOfHom f

/-- Coercion of a positive inequality to an inequality of underlying naturals. -/
theorem nat_le_of_pnat_le {m n : ℕ+} (h : m ≤ n) : (m : ℕ) ≤ n := h

/-- Tensor product of two commutative rings over a common base, given the structure maps. -/
def tensorOver {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : R →+* B) : CommRingCat.{u} :=
  -- Local instance justification (noncanonical choice): `Algebra R A` is the algebra structure of the supplied hom `f`, not a global instance.
  letI := f.toAlgebra
  -- Local instance justification (noncanonical choice): `Algebra R B` is the algebra structure of the supplied hom `g`, not a global instance.
  letI := g.toAlgebra
  CommRingCat.of (A ⊗[R] B)

/-- The right inclusion into `tensorOver f g`. -/
def tensorOverIncludeRight {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : R →+* B) : B →+* tensorOver f g :=
  -- Local instance justification (noncanonical choice): `includeRight` needs the algebra structure of the supplied hom `f`.
  letI := f.toAlgebra
  -- Local instance justification (noncanonical choice): `includeRight` needs the algebra structure of the supplied hom `g`.
  letI := g.toAlgebra
  Algebra.TensorProduct.includeRight.toRingHom

/-- The left inclusion into `tensorOver f g`. -/
def tensorOverIncludeLeft {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : R →+* B) : A →+* tensorOver f g :=
  -- Local instance justification (noncanonical choice): `includeLeftRingHom` needs the algebra structure of the supplied hom `f`.
  letI := f.toAlgebra
  -- Local instance justification (noncanonical choice): `includeLeftRingHom` needs the algebra structure of the supplied hom `g`.
  letI := g.toAlgebra
  Algebra.TensorProduct.includeLeftRingHom

/-- Commuting squares of ring homomorphisms induce a homomorphism of tensor products. -/
def tensorOverMap {R A B A' B' : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (f : R →+* A) (g : R →+* B) (f' : R →+* A') (g' : R →+* B')
    (hA : A →+* A') (hB : B →+* B')
    (hf : hA.comp f = f') (hg : hB.comp g = g') :
    tensorOver f g →+* tensorOver f' g' :=
  -- Local instance justification (noncanonical choice): domain tensor uses the algebra structure of the supplied hom `f`.
  letI := f.toAlgebra
  -- Local instance justification (noncanonical choice): domain tensor uses the algebra structure of the supplied hom `g`.
  letI := g.toAlgebra
  -- Local instance justification (noncanonical choice): codomain tensor uses the algebra structure of the supplied hom `f'`.
  letI := f'.toAlgebra
  -- Local instance justification (noncanonical choice): codomain tensor uses the algebra structure of the supplied hom `g'`.
  letI := g'.toAlgebra
  (Algebra.TensorProduct.map
      ({ hA with commutes' := fun r ↦ RingHom.congr_fun hf r } : A →ₐ[R] A')
      ({ hB with commutes' := fun r ↦ RingHom.congr_fun hg r } : B →ₐ[R] B')).toRingHom

/-- Ring homomorphisms agreeing on the common base induce a homomorphism from the tensor product. -/
def tensorOverLift {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (g : R →+* B) (hA : A →+* C) (hB : B →+* C)
    (hfg : hA.comp f = hB.comp g) :
    tensorOver f g →+* C :=
  -- Local instance justification (noncanonical choice): domain tensor uses the algebra structure of the supplied hom `f`.
  letI := f.toAlgebra
  -- Local instance justification (noncanonical choice): domain tensor uses the algebra structure of the supplied hom `g`.
  letI := g.toAlgebra
  -- Local instance justification (noncanonical choice): the target algebra over `R` is the composite `hA.comp f`, not a global instance.
  letI := (hA.comp f).toAlgebra
  (Algebra.TensorProduct.lift
      ({ hA with commutes' := fun _ ↦ rfl } : A →ₐ[R] C)
      ({ hB with commutes' := fun r ↦ (RingHom.congr_fun hfg r).symm } : B →ₐ[R] C)
      (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp] private theorem tensorOverLift_comp_includeLeft {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (g : R →+* B) (hA : A →+* C) (hB : B →+* C)
    (hfg : hA.comp f = hB.comp g) :
    (tensorOverLift f g hA hB hfg).comp (tensorOverIncludeLeft f g) = hA := by
  -- These local algebra structures are the supplied ring homomorphisms.
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (hA.comp f).toAlgebra
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.lift_comp_includeLeft
      ({ hA with commutes' := fun _ ↦ rfl } : A →ₐ[R] C)
      ({ hB with commutes' := fun r ↦ (RingHom.congr_fun hfg r).symm } : B →ₐ[R] C)
      (fun _ _ ↦ Commute.all _ _))

@[simp] private theorem tensorOverLift_comp_includeRight {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (g : R →+* B) (hA : A →+* C) (hB : B →+* C)
    (hfg : hA.comp f = hB.comp g) :
    (tensorOverLift f g hA hB hfg).comp (tensorOverIncludeRight f g) = hB := by
  -- These local algebra structures are the supplied ring homomorphisms.
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := (hA.comp f).toAlgebra
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.lift_comp_includeRight'
      ({ hA with commutes' := fun _ ↦ rfl } : A →ₐ[R] C)
      ({ hB with commutes' := fun r ↦ (RingHom.congr_fun hfg r).symm } : B →ₐ[R] C)
      (fun _ _ ↦ Commute.all _ _))

private theorem tensorOver_hom_ext {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    (f : R →+* A) (g : R →+* B) {h k : AdicAlgebraSystem.tensorOver f g →+* C}
    (hl : h.comp (tensorOverIncludeLeft f g) = k.comp (tensorOverIncludeLeft f g))
    (hr : h.comp (tensorOverIncludeRight f g) = k.comp (tensorOverIncludeRight f g)) :
    h = k := by
  -- Extensionality uses the algebra structures of the two supplied scalar maps.
  letI := f.toAlgebra
  letI := g.toAlgebra
  exact Algebra.TensorProduct.ringHom_ext hl hr

@[simp] private theorem tensorOverMap_comp_includeLeft {R A B A' B' : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (f : R →+* A) (g : R →+* B) (f' : R →+* A') (g' : R →+* B')
    (hA : A →+* A') (hB : B →+* B')
    (hf : hA.comp f = f') (hg : hB.comp g = g') :
    (AdicAlgebraSystem.tensorOverMap f g f' g' hA hB hf hg).comp
        (tensorOverIncludeLeft f g) = (tensorOverIncludeLeft f' g').comp hA := by
  -- Both tensors use the algebra structures of the four supplied scalar maps.
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := f'.toAlgebra
  letI := g'.toAlgebra
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp_includeLeft
      ({ hA with commutes' := fun r ↦ RingHom.congr_fun hf r } : A →ₐ[R] A')
      ({ hB with commutes' := fun r ↦ RingHom.congr_fun hg r } : B →ₐ[R] B'))

@[simp] private theorem tensorOverMap_comp_includeRight {R A B A' B' : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (f : R →+* A) (g : R →+* B) (f' : R →+* A') (g' : R →+* B')
    (hA : A →+* A') (hB : B →+* B')
    (hf : hA.comp f = f') (hg : hB.comp g = g') :
    (AdicAlgebraSystem.tensorOverMap f g f' g' hA hB hf hg).comp
        (tensorOverIncludeRight f g) = (tensorOverIncludeRight f' g').comp hB := by
  -- Both tensors use the algebra structures of the four supplied scalar maps.
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := f'.toAlgebra
  letI := g'.toAlgebra
  exact congrArg AlgHom.toRingHom
    (Algebra.TensorProduct.map_comp_includeRight
      ({ hA with commutes' := fun r ↦ RingHom.congr_fun hf r } : A →ₐ[R] A')
      ({ hB with commutes' := fun r ↦ RingHom.congr_fun hg r } : B →ₐ[R] B'))

variable {A : Type u} [CommRing A]

/-- The stage ring homomorphism of a morphism of inverse systems of algebras. -/
def stageHom {I : Ideal A} {B B' : Under (quotientSystem I)} (f : B ⟶ B') (n : ℕ+) :
    B.right.stage n →+* B'.right.stage n :=
  (Under.Hom.right f).app (OrderDual.toDual n) |>.hom

/-- The stage algebra homomorphism of a morphism of inverse systems of algebras. -/
def stageAlgHom {I : Ideal A} {B B' : Under (quotientSystem I)} (f : B ⟶ B') (n : ℕ+) :
    B.right.stage n →ₐ[A ⧸ I ^ (n : ℕ)] B'.right.stage n where
  toRingHom := stageHom f n
  commutes' := by
    intro r
    exact congrArg (fun t ↦ (t.app (OrderDual.toDual n)).hom r) (Under.w f)

variable {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂]

/-- The containment `φ(I₁ ^ (c * n)) ⊆ I₂ ^ n` induced by `φ(I₁ ^ c) ⊆ I₂`. -/
theorem map_pow_le (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) (n : ℕ+) :
    Ideal.map φ (I₁ ^ (c * (n : ℕ))) ≤ I₂ ^ (n : ℕ) := by
  rw [pow_mul, Ideal.map_pow]
  exact pow_le_pow_left' hI _

/-- The power `I₁ ^ (c * n)` lies in the inverse image of `I₂ ^ n` under `φ`. -/
theorem map_pow_le_comap (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) (n : ℕ+) :
    I₁ ^ (stretchIndex hc n : ℕ) ≤ (I₂ ^ (n : ℕ)).comap φ :=
  Ideal.map_le_iff_le_comap.mp (map_pow_le φ I₁ I₂ hc hI n)

/-- The induced stage maps `A₁ ⧸ I₁ ^ (c * n) →+* A₂ ⧸ I₂ ^ n`. -/
def baseChangeHom (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) (n : ℕ+) :
    A₁ ⧸ I₁ ^ (stretchIndex hc n : ℕ) →+* A₂ ⧸ I₂ ^ (n : ℕ) :=
  Ideal.quotientMap (I₂ ^ (n : ℕ)) φ (map_pow_le_comap φ I₁ I₂ hc hI n)

/-- `baseChangeHom` sends the class of `x` to the class of `φ x`. -/
theorem baseChangeHom_mk (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) (n : ℕ+) (x : A₁) :
    baseChangeHom φ I₁ I₂ hc hI n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (φ x) := rfl

/-- The tensor stage `B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`. -/
def baseChangeStage (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : Under (quotientSystem I₁)) (n : ℕ+) : CommRingCat.{u} :=
  tensorOver (stageAlgebraMap I₁ B (stretchIndex hc n))
    (baseChangeHom φ I₁ I₂ hc hI n)

private theorem baseChangeStageMap_compatible
    (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {m n : ℕ+} (hmn : m ≤ n) (B : Under (quotientSystem I₁)) :
    ((tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc m))
        (baseChangeHom φ I₁ I₂ hc hI m)).comp
      (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc hmn)).hom).comp
        (stageAlgebraMap I₁ B (stretchIndex hc n)) =
    ((tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc m))
        (baseChangeHom φ I₁ I₂ hc hI m)).comp
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (nat_le_of_pnat_le hmn)))).comp
        (baseChangeHom φ I₁ I₂ hc hI n) := by
  apply Ideal.Quotient.ringHom_ext
  ext a
  have hn := congrArg (fun t ↦ t.hom (Ideal.Quotient.mk _ a))
    (B.hom.naturality
      (homOfLE (OrderDual.toDual_le_toDual.mpr (stretchIndex_mono hc hmn))))
  change stageAlgebraMap I₁ B (stretchIndex hc m) (Ideal.Quotient.mk _ a) =
    (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc hmn)).hom
      (stageAlgebraMap I₁ B (stretchIndex hc n) (Ideal.Quotient.mk _ a)) at hn
  change tensorOverIncludeLeft _ _
      ((OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc hmn)).hom
        (stageAlgebraMap I₁ B (stretchIndex hc n) (Ideal.Quotient.mk _ a))) = _
  rw [← hn]
  -- Local instance justification (noncanonical choice): tensor balancing uses the supplied stage structure map.
  letI := (stageAlgebraMap I₁ B (stretchIndex hc m)).toAlgebra
  -- Local instance justification (noncanonical choice): tensor balancing uses the supplied quotient base-change map.
  letI := (baseChangeHom φ I₁ I₂ hc hI m).toAlgebra
  exact congrArg (fun t ↦ t (Ideal.Quotient.mk _ a))
    (show (tensorOverIncludeLeft _ _).comp (stageAlgebraMap I₁ B (stretchIndex hc m)) =
      (tensorOverIncludeRight _ _).comp (baseChangeHom φ I₁ I₂ hc hI m) from
      Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap)

/-- Transition maps of the tensored inverse system. -/
def baseChangeStageMap (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {m n : ℕ+} (hmn : m ≤ n) (B : Under (quotientSystem I₁)) :
    baseChangeStage φ I₁ I₂ hc hI B n ⟶ baseChangeStage φ I₁ I₂ hc hI B m :=
  CommRingCat.ofHom
    (tensorOverLift
      (stageAlgebraMap I₁ B (stretchIndex hc n))
      (baseChangeHom φ I₁ I₂ hc hI n)
      (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc m))
          (baseChangeHom φ I₁ I₂ hc hI m) |>.comp
        (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc hmn)).hom)
      (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc m))
          (baseChangeHom φ I₁ I₂ hc hI m) |>.comp
        (Ideal.Quotient.factor
          (Ideal.pow_le_pow_right (nat_le_of_pnat_le hmn))))
      (by exact baseChangeStageMap_compatible φ I₁ I₂ hc hI hmn B))

private theorem baseChangeStageMap_includeLeft
    (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {m n : ℕ+} (hmn : m ≤ n) (B : Under (quotientSystem I₁)) :
    (baseChangeStageMap φ I₁ I₂ hc hI hmn B).hom.comp
        (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)) =
      (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc m))
        (baseChangeHom φ I₁ I₂ hc hI m)).comp
        (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc hmn)).hom := by
  exact tensorOverLift_comp_includeLeft _ _ _ _
    (baseChangeStageMap_compatible φ I₁ I₂ hc hI hmn B)

private theorem baseChangeStageMap_includeRight
    (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {m n : ℕ+} (hmn : m ≤ n) (B : Under (quotientSystem I₁)) :
    (baseChangeStageMap φ I₁ I₂ hc hI hmn B).hom.comp
        (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)) =
      (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc m))
        (baseChangeHom φ I₁ I₂ hc hI m)).comp
        (Ideal.Quotient.factor (Ideal.pow_le_pow_right (nat_le_of_pnat_le hmn))) := by
  exact tensorOverLift_comp_includeRight _ _ _ _
    (baseChangeStageMap_compatible φ I₁ I₂ hc hI hmn B)

set_option maxHeartbeats 800000 in
/-- The inverse system `n ↦ B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`. -/
def baseChangeSystem (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : Under (quotientSystem I₁)) : PNatInverseSystem CommRingCat.{u} where
  obj i := baseChangeStage φ I₁ I₂ hc hI B (OrderDual.ofDual i)
  map f := baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom f) B
  map_id := by
    intro i
    apply CommRingCat.hom_ext
    apply tensorOver_hom_ext
    · erw [baseChangeStageMap_includeLeft]
      change (tensorOverIncludeLeft
        (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i)))
        (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))).comp
        (B.right.map (𝟙 _)).hom = _
      erw [B.right.map_id]
      rfl
    · erw [baseChangeStageMap_includeRight, Ideal.Quotient.factor_eq]
      rfl
  map_comp := by
    intro i j k f g
    apply CommRingCat.hom_ext
    change (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom (f ≫ g)) B).hom =
      (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp
        (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).hom
    apply tensorOver_hom_ext
    · let l := (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)))
      let qf := (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc (ofDual_le_of_hom f))).hom
      let qg := (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc (ofDual_le_of_hom g))).hom
      have ht : (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc (ofDual_le_of_hom (f ≫ g)))).hom = qg.comp qf := congrArg (fun t ↦ t.hom) (B.right.map_comp
        (homOfLE (OrderDual.toDual_le_toDual.mpr (stretchIndex_mono hc (ofDual_le_of_hom f))))
        (homOfLE (OrderDual.toDual_le_toDual.mpr (stretchIndex_mono hc (ofDual_le_of_hom g)))))
      calc
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from l.comp (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc (ofDual_le_of_hom (f ≫ g)))).hom) :=
          baseChangeStageMap_includeLeft φ I₁ I₂ hc hI (ofDual_le_of_hom (f ≫ g)) B
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from l.comp (qg.comp qf)) := congrArg (fun h ↦ l.comp h) ht
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (l.comp qg).comp qf) := rfl
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from ((baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual j))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual j)))).comp qf) :=
          congrArg (fun h ↦ h.comp qf)
            (baseChangeStageMap_includeLeft φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).symm
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp ((tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual j))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual j))).comp qf)) := rfl
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp ((baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).hom.comp (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))))) :=
          congrArg (fun h ↦ (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp h)
            (baseChangeStageMap_includeLeft φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).symm
        _ = (show B.right.stage (stretchIndex hc (OrderDual.ofDual i)) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from _) := rfl
    · let l := (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)))
      let qf := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I₂) (nat_le_of_pnat_le (ofDual_le_of_hom f))))
      let qg := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I₂) (nat_le_of_pnat_le (ofDual_le_of_hom g))))
      have ht : (Ideal.Quotient.factor (Ideal.pow_le_pow_right (nat_le_of_pnat_le (ofDual_le_of_hom (f ≫ g))))) = qg.comp qf := (Ideal.Quotient.factor_comp
        (Ideal.pow_le_pow_right (I := I₂) (nat_le_of_pnat_le (ofDual_le_of_hom f)))
        (Ideal.pow_le_pow_right (I := I₂) (nat_le_of_pnat_le (ofDual_le_of_hom g)))).symm
      calc
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from l.comp (Ideal.Quotient.factor (Ideal.pow_le_pow_right (nat_le_of_pnat_le (ofDual_le_of_hom (f ≫ g)))))) :=
          baseChangeStageMap_includeRight φ I₁ I₂ hc hI (ofDual_le_of_hom (f ≫ g)) B
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from l.comp (qg.comp qf)) := congrArg (fun h ↦ l.comp h) ht
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (l.comp qg).comp qf) := rfl
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from ((baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual j))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual j)))).comp qf) :=
          congrArg (fun h ↦ h.comp qf)
            (baseChangeStageMap_includeRight φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).symm
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp ((tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual j))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual j))).comp qf)) := rfl
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp ((baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).hom.comp (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))))) :=
          congrArg (fun h ↦ (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom g) B).hom.comp h)
            (baseChangeStageMap_includeRight φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).symm
        _ = (show A₂ ⧸ I₂ ^ ((OrderDual.ofDual i : ℕ+) : ℕ) →+* tensorOver (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual k))) (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual k)) from _) := rfl

/-- Structure maps `A₂ ⧸ I₂ ^ n → B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`. -/
def baseChangeStructure (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : Under (quotientSystem I₁)) :
    quotientSystem I₂ ⟶ baseChangeSystem φ I₁ I₂ hc hI B where
  app i :=
    CommRingCat.ofHom
      (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i)))
        (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i)))
  naturality := by
    intro i j f
    apply CommRingCat.hom_ext
    exact (baseChangeStageMap_includeRight φ I₁ I₂ hc hI (ofDual_le_of_hom f) B).symm

set_option maxHeartbeats 800000 in
/-- Functoriality of `baseChangeSystem` in morphisms of systems. -/
def baseChangeSystemMap (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {B B' : Under (quotientSystem I₁)} (f : B ⟶ B') :
    baseChangeSystem φ I₁ I₂ hc hI B ⟶ baseChangeSystem φ I₁ I₂ hc hI B' where
  app i :=
    CommRingCat.ofHom
      (tensorOverMap
        (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i)))
        (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))
        (stageAlgebraMap I₁ B' (stretchIndex hc (OrderDual.ofDual i)))
        (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))
        (stageHom f (stretchIndex hc (OrderDual.ofDual i)))
        (RingHom.id _)
        (by
          ext r
          exact (stageAlgHom f (stretchIndex hc (OrderDual.ofDual i))).commutes r)
        (RingHom.id_comp _))
  naturality := by
    intro i j t
    apply CommRingCat.hom_ext
    let F (n : ℕ+) := tensorOverMap
      (stageAlgebraMap I₁ B (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n)
      (stageAlgebraMap I₁ B' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n)
      (stageHom f (stretchIndex hc n)) (RingHom.id _)
      (by
        ext r
        exact (stageAlgHom f (stretchIndex hc n)).commutes r)
      (RingHom.id_comp _)
    change (F (OrderDual.ofDual j)).comp
        (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom t) B).hom =
      (baseChangeStageMap φ I₁ I₂ hc hI (ofDual_le_of_hom t) B').hom.comp
        (F (OrderDual.ofDual i))
    let l (B₀ : Under (quotientSystem I₁)) (n : ℕ+) :=
      tensorOverIncludeLeft (stageAlgebraMap I₁ B₀ (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n)
    let r (B₀ : Under (quotientSystem I₁)) (n : ℕ+) :=
      tensorOverIncludeRight (stageAlgebraMap I₁ B₀ (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n)
    have hl (n : ℕ+) : (F n).comp (l B n) =
        (l B' n).comp (stageHom f (stretchIndex hc n)) :=
      tensorOverMap_comp_includeLeft _ _ _ _ _ _
        (by ext x; exact (stageAlgHom f (stretchIndex hc n)).commutes x)
        (RingHom.id_comp _)
    have hr (n : ℕ+) : (F n).comp (r B n) = r B' n :=
      (tensorOverMap_comp_includeRight _ _ _ _ _ _
        (by ext x; exact (stageAlgHom f (stretchIndex hc n)).commutes x)
        (RingHom.id_comp _)).trans (RingHom.comp_id _)
    let ni := OrderDual.ofDual i
    let nj := OrderDual.ofDual j
    let h := ofDual_le_of_hom t
    let T := (baseChangeStageMap φ I₁ I₂ hc hI h B).hom
    let T' := (baseChangeStageMap φ I₁ I₂ hc hI h B').hom
    let q := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I₂) (nat_le_of_pnat_le h))
    let b := (OrderDualInverseSystem.transitionMap B.right (stretchIndex_mono hc h)).hom
    let b' := (OrderDualInverseSystem.transitionMap B'.right (stretchIndex_mono hc h)).hom
    have hn : (stageHom f (stretchIndex hc nj)).comp b =
        b'.comp (stageHom f (stretchIndex hc ni)) :=
      congrArg (fun k ↦ k.hom) ((Under.Hom.right f).naturality
        (homOfLE (OrderDual.toDual_le_toDual.mpr (stretchIndex_mono hc h))))
    apply tensorOver_hom_ext
    · calc
        _ = (F nj).comp (T.comp (l B ni)) := rfl
        _ = (F nj).comp ((l B nj).comp b) :=
          congrArg (fun z ↦ (F nj).comp z)
            (baseChangeStageMap_includeLeft φ I₁ I₂ hc hI h B)
        _ = ((F nj).comp (l B nj)).comp b := rfl
        _ = ((l B' nj).comp (stageHom f (stretchIndex hc nj))).comp b :=
          congrArg (fun z ↦ z.comp b) (hl nj)
        _ = (l B' nj).comp ((stageHom f (stretchIndex hc nj)).comp b) := rfl
        _ = (l B' nj).comp (b'.comp (stageHom f (stretchIndex hc ni))) :=
          congrArg (fun z ↦ (l B' nj).comp z) hn
        _ = ((l B' nj).comp b').comp (stageHom f (stretchIndex hc ni)) := rfl
        _ = (T'.comp (l B' ni)).comp (stageHom f (stretchIndex hc ni)) :=
          congrArg (fun z ↦ z.comp (stageHom f (stretchIndex hc ni)))
            (baseChangeStageMap_includeLeft φ I₁ I₂ hc hI h B').symm
        _ = T'.comp ((l B' ni).comp (stageHom f (stretchIndex hc ni))) := rfl
        _ = T'.comp ((F ni).comp (l B ni)) := congrArg (fun z ↦ T'.comp z) (hl ni).symm
        _ = _ := rfl
    · calc
        _ = (F nj).comp (T.comp (r B ni)) := rfl
        _ = (F nj).comp ((r B nj).comp q) :=
          congrArg (fun z ↦ (F nj).comp z)
            (baseChangeStageMap_includeRight φ I₁ I₂ hc hI h B)
        _ = ((F nj).comp (r B nj)).comp q := rfl
        _ = (r B' nj).comp q := congrArg (fun z ↦ z.comp q) (hr nj)
        _ = T'.comp (r B' ni) :=
          (baseChangeStageMap_includeRight φ I₁ I₂ hc hI h B').symm
        _ = T'.comp ((F ni).comp (r B ni)) := congrArg (fun z ↦ T'.comp z) (hr ni).symm
        _ = _ := rfl

private theorem baseChangeSystemMap_includeLeft
    (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {B B' : Under (quotientSystem I₁)} (f : B ⟶ B') (n : ℕ+) :
    ((baseChangeSystemMap φ I₁ I₂ hc hI f).app (OrderDual.toDual n)).hom.comp
        (tensorOverIncludeLeft (stageAlgebraMap I₁ B (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)) =
      (tensorOverIncludeLeft (stageAlgebraMap I₁ B' (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n)).comp (stageHom f (stretchIndex hc n)) := by
  exact tensorOverMap_comp_includeLeft _ _ _ _ _ _
    (by ext x; exact (stageAlgHom f (stretchIndex hc n)).commutes x)
    (RingHom.id_comp _)

private theorem baseChangeSystemMap_includeRight
    (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {B B' : Under (quotientSystem I₁)} (f : B ⟶ B') (n : ℕ+) :
    ((baseChangeSystemMap φ I₁ I₂ hc hI f).app (OrderDual.toDual n)).hom.comp
        (tensorOverIncludeRight (stageAlgebraMap I₁ B (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)) =
      tensorOverIncludeRight (stageAlgebraMap I₁ B' (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n) := by
  exact (tensorOverMap_comp_includeRight _ _ _ _ _ _
    (by ext x; exact (stageAlgHom f (stretchIndex hc n)).commutes x)
    (RingHom.id_comp _)).trans (RingHom.comp_id _)

set_option maxHeartbeats 800000 in
/-- Ambient base change on inverse systems of algebras over the adic quotient towers. -/
def underBaseChange (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) :
    Under (quotientSystem I₁) ⥤ Under (quotientSystem I₂) where
  obj B := Under.mk (baseChangeStructure φ I₁ I₂ hc hI B)
  map f := Under.homMk (baseChangeSystemMap φ I₁ I₂ hc hI f) (by
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    exact baseChangeSystemMap_includeRight φ I₁ I₂ hc hI f (OrderDual.ofDual i))
  map_id := by
    intro B
    apply Under.UnderMorphism.ext
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    apply tensorOver_hom_ext
    · calc
        _ = (tensorOverIncludeLeft
            (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i)))
            (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i))).comp
            (stageHom (𝟙 B) (stretchIndex hc (OrderDual.ofDual i))) :=
          baseChangeSystemMap_includeLeft φ I₁ I₂ hc hI (𝟙 B) (OrderDual.ofDual i)
        _ = _ := by ext x; rfl
    · calc
        _ = tensorOverIncludeRight
            (stageAlgebraMap I₁ B (stretchIndex hc (OrderDual.ofDual i)))
            (baseChangeHom φ I₁ I₂ hc hI (OrderDual.ofDual i)) :=
          baseChangeSystemMap_includeRight φ I₁ I₂ hc hI (𝟙 B) (OrderDual.ofDual i)
        _ = _ := by ext x; rfl
  map_comp := by
    intro B B' B'' f g
    apply Under.UnderMorphism.ext
    apply NatTrans.ext
    funext i
    apply CommRingCat.hom_ext
    let n := OrderDual.ofDual i
    let F := ((baseChangeSystemMap φ I₁ I₂ hc hI f).app i).hom
    let G := ((baseChangeSystemMap φ I₁ I₂ hc hI g).app i).hom
    let l (B₀ : Under (quotientSystem I₁)) :=
      tensorOverIncludeLeft (stageAlgebraMap I₁ B₀ (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n)
    let r (B₀ : Under (quotientSystem I₁)) :=
      tensorOverIncludeRight (stageAlgebraMap I₁ B₀ (stretchIndex hc n))
        (baseChangeHom φ I₁ I₂ hc hI n)
    apply tensorOver_hom_ext
    · calc
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from (l B'').comp (stageHom (f ≫ g) (stretchIndex hc n))) :=
          baseChangeSystemMap_includeLeft φ I₁ I₂ hc hI (f ≫ g) n
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from ((l B'').comp (stageHom g (stretchIndex hc n))).comp
            (stageHom f (stretchIndex hc n))) := by ext x; rfl
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from (G.comp (l B')).comp (stageHom f (stretchIndex hc n))) :=
          congrArg (fun z ↦ z.comp (stageHom f (stretchIndex hc n)))
            (baseChangeSystemMap_includeLeft φ I₁ I₂ hc hI g n).symm
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from G.comp ((l B').comp (stageHom f (stretchIndex hc n)))) := rfl
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from G.comp (F.comp (l B))) :=
          congrArg (fun z ↦ G.comp z)
            (baseChangeSystemMap_includeLeft φ I₁ I₂ hc hI f n).symm
        _ = (show B.right.stage (stretchIndex hc n) →+* tensorOver (stageAlgebraMap I₁ B'' (stretchIndex hc n)) (baseChangeHom φ I₁ I₂ hc hI n) from _) := rfl
    · calc
        _ = r B'' := baseChangeSystemMap_includeRight φ I₁ I₂ hc hI (f ≫ g) n
        _ = G.comp (r B') := (baseChangeSystemMap_includeRight φ I₁ I₂ hc hI g n).symm
        _ = G.comp (F.comp (r B)) :=
          congrArg (fun z ↦ G.comp z)
            (baseChangeSystemMap_includeRight φ I₁ I₂ hc hI f n).symm
        _ = _ := rfl

/-- Stagewise base change preserves finite type and bijectivity of the successor quotients. -/
instance instIsObjectUnderBaseChange (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : Under (quotientSystem I₁)) [IsObject I₁ B] :
    IsObject I₂ ((underBaseChange φ I₁ I₂ hc hI).obj B) := sorry

/-- The base-change functor on finite-type adic inverse systems sends `(B n)` to
`B (c * n) ⊗[A₁ ⧸ I₁ ^ (c * n)] (A₂ ⧸ I₂ ^ n)`. -/
def baseChange (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂) :
    AdicAlgebraSystem A₁ I₁ ⥤ AdicAlgebraSystem A₂ I₂ where
  obj B := of A₂ I₂ ((underBaseChange φ I₁ I₂ hc hI).obj B.obj)
  map f := ofHom ((underBaseChange φ I₁ I₂ hc hI).map f.hom)
  map_id := by
    intro B
    apply ObjectProperty.hom_ext
    exact (underBaseChange φ I₁ I₂ hc hI).map_id B.obj
  map_comp := by
    intro B B' B'' f g
    apply ObjectProperty.hom_ext
    exact (underBaseChange φ I₁ I₂ hc hI).map_comp f.hom g.hom

/-- The underlying inverse system of `baseChange.obj B` has the prescribed tensor stages. -/
theorem baseChange_obj (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : AdicAlgebraSystem A₁ I₁) (n : ℕ+) :
    ((baseChange φ I₁ I₂ hc hI).obj B).obj.right.stage n =
      baseChangeStage φ I₁ I₂ hc hI B.obj n := by rfl

/-- Stage maps of `baseChange.map f` are the tensor product of the system map at `c * n` with `id`. -/
theorem baseChange_map (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    {B B' : AdicAlgebraSystem A₁ I₁} (f : B ⟶ B') (n : ℕ+) :
    (Under.Hom.right ((baseChange φ I₁ I₂ hc hI).map f).hom).app (OrderDual.toDual n) =
      CommRingCat.ofHom
        (tensorOverMap
          (stageAlgebraMap I₁ B.obj (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)
          (stageAlgebraMap I₁ B'.obj (stretchIndex hc n))
          (baseChangeHom φ I₁ I₂ hc hI n)
          (stageHom f.hom (stretchIndex hc n))
          (RingHom.id _)
          (by
            ext r
            exact (stageAlgHom f.hom (stretchIndex hc n)).commutes r)
          (RingHom.id_comp _)) := by rfl

/-- Stages of the image system are finite type over `A₂ ⧸ I₂ ^ n`. -/
theorem preservesFiniteType (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : AdicAlgebraSystem A₁ I₁) (n : ℕ+) :
    (stageAlgebraMap I₂ ((baseChange φ I₁ I₂ hc hI).obj B).obj n).FiniteType :=
  finiteType_stage n

/-- Successor maps of the image system induce `B'_{n+1} ⧸ I₂ ^ n B'_{n+1} ≅ B'ₙ`. -/
theorem preservesStepIso (φ : A₁ →+* A₂) (I₁ : Ideal A₁) (I₂ : Ideal A₂)
    {c : ℕ} (hc : 1 ≤ c) (hI : Ideal.map φ (I₁ ^ c) ≤ I₂)
    (B : AdicAlgebraSystem A₁ I₁) (n : ℕ+) :
    Function.Bijective
      (stepQuotientHom I₂ ((baseChange φ I₁ I₂ hc hI).obj B).obj n) :=
  IsObject.bijective_stepQuotientHom n

end AdicAlgebraSystem
