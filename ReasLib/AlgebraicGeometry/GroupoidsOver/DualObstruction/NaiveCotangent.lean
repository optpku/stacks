module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.Surjective
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Augmentation
public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation.FixedObject

/-!
# Naive cotangent evaluations of dual obstruction classes

Evaluation of a class in `H¹(K ⊗^L NL{A⁄Λ})` along `NL{A⁄Λ} ⟶ I⟦1⟧` and
along `NL{A⁄Λ} ⟶ Ω{A⁄Λ}`, together with the connecting map of a short exact
sequence of kernels and compatibility of obstruction classes with its connecting map.
-/

@[expose] public section

open scoped Module.CommOpposite

open CategoryTheory AlgebraicGeometry Functor
open HomologicalComplex ComplexShape AlgebraicGeometry.Deformation
open CategoryTheory.Pretriangulated
open MvPolynomial
open scoped NaiveCotangent

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

section HomologyTensorDerived

variable {A : Type u} [CommRing A]

/-- The `n`-th homology of the derived tensor of a complex `K` with an object of
`D(A)`. -/
def homologyTensorDerived (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ)
    (X : DerivedCategory (ModuleCat.{u} A)) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
    ((DerivedCategory.derivedTensorProduct (DerivedCategory.Q.obj K)).obj X)

/-- `homologyTensorDerived K n X` is homology of the derived tensor of `X` with
`K`. -/
theorem homologyTensorDerived_eq (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    homologyTensorDerived K n X =
      (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
        ((DerivedCategory.derivedTensorProduct (DerivedCategory.Q.obj K)).obj X) :=
  rfl

end HomologyTensorDerived

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} [HasStrongRimSchlessinger X]


namespace DualObstruction

/-- The structure morphism `Λ ⟶ A` of dual obstruction data, as a morphism of
commutative rings. -/
def baseHom (𝒟 : DualObstruction X) :
    CommRingCat.of 𝒟.base ⟶ CommRingCat.of 𝒟.carrier :=
  CommRingCat.ofHom (algebraMap 𝒟.base 𝒟.carrier)

/-- `baseHom` is `algebraMap` of the stored factorization through `Spec(Λ)`. -/
theorem baseHom_eq (𝒟 : DualObstruction X) :
    𝒟.baseHom = CommRingCat.ofHom (algebraMap 𝒟.base 𝒟.carrier) :=
  rfl

/-- The Kähler module `Ω{A⁄Λ}` attached to dual obstruction data. -/
def kaehler (𝒟 : DualObstruction X) : ModuleCat.{u} 𝒟.carrier :=
  CommRingCat.KaehlerDifferential 𝒟.baseHom

/-- `kaehler` is `CommRingCat.KaehlerDifferential` of `baseHom`. -/
theorem kaehler_eq (𝒟 : DualObstruction X) :
    𝒟.kaehler = CommRingCat.KaehlerDifferential 𝒟.baseHom :=
  rfl

/-- Image of `Spec(A') → S` lies in the affine open `Spec(Λ)`, since the
nilpotent thickening is a homeomorphism onto `Spec(A)` and `Spec(A) → S`
factors through `𝒟.openImmersion`. -/
theorem sourceToS_range_subset_openImmersion (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Set.range σ.sourceToS ⊆ Set.range 𝒟.openImmersion := by
  have hsurj {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
      [f.IsSquareZeroExtension] : AlgebraicGeometry.Surjective
        (Spec.map (CommRingCat.ofHom f)) := by
    rw [surjective_iff]
    change Function.Surjective (PrimeSpectrum.comap f)
    apply (PrimeSpectrum.isHomeomorph_comap f (fun x => by
      obtain ⟨y, hy⟩ := (RingHom.IsSquareZeroExtension.surjective (f := f)) x
      exact ⟨1, Nat.zero_lt_one, ⟨y, by simpa using hy⟩⟩) (by
        intro x hx
        rw [mem_nilradical]
        refine ⟨2, ?_⟩
        have hmem : x ^ 2 ∈ RingHom.ker f ^ 2 := by
          simpa [pow_two] using Ideal.mul_mem_mul hx hx
        rw [RingHom.IsSquareZeroExtension.ker_sq_eq_bot] at hmem
        simpa using hmem)).surjective
  rw [Set.range_subset_iff]
  intro y
  have hσ' := hσ
  rcases σ with ⟨ξσ, sourceσ, extensionσ, toSσ, compσ⟩
  dsimp only [DeformationSituation.IsOver] at hσ'
  cases hσ'
  letI := hsurj extensionσ.hom
  obtain ⟨z, hz⟩ := (Spec.map (CommRingCat.ofHom extensionσ.hom)).surjective y
  refine ⟨(Spec.map (CommRingCat.ofHom (algebraMap 𝒟.base 𝒟.carrier))) z, ?_⟩
  calc
    𝒟.openImmersion (Spec.map (CommRingCat.ofHom (algebraMap 𝒟.base 𝒟.carrier)) z) = 𝒟.toS z := by
      have h := congrArg (fun f : Spec (CommRingCat.of 𝒟.carrier) ⟶ S => f z) 𝒟.factor
      exact h.symm
    _ = 𝒟.toS z := by rfl
    _ = toSσ ((Spec.map (CommRingCat.ofHom extensionσ.hom)) z) := by
      have h := congrArg (fun f : Spec (CommRingCat.of 𝒟.carrier) ⟶ S => f z) compσ
      exact h.symm
    _ = toSσ y := by rw [hz]

/-- The unique scheme morphism `Spec(A') ⟶ Spec(Λ)` lifting `sourceToS` through
the open immersion. -/
def sourceSpecHom (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Spec (CommRingCat.of σ.source) ⟶ Spec (CommRingCat.of 𝒟.base) :=
  IsOpenImmersion.lift 𝒟.openImmersion σ.sourceToS
    (𝒟.sourceToS_range_subset_openImmersion hσ)

/-- `sourceSpecHom` recovers `sourceToS` after composing with the open
immersion. -/
theorem sourceSpecHom_comp (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.sourceSpecHom hσ ≫ 𝒟.openImmersion = σ.sourceToS := by
  exact IsOpenImmersion.lift_fac _ _ _

/-- The structure map `Λ → A'` of a deformation situation over `𝒟`, obtained by
factoring `σ.sourceToS` through `𝒟.openImmersion`. -/
def sourceBaseHom (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) : 𝒟.base →+* σ.source :=
  (Spec.preimage (𝒟.sourceSpecHom hσ)).hom

/-- `sourceBaseHom` is the ring map underlying `sourceSpecHom`. -/
theorem sourceBaseHom_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.sourceBaseHom hσ = (Spec.preimage (𝒟.sourceSpecHom hσ)).hom :=
  rfl

/-- `Spec.map` of `sourceBaseHom` recovers `sourceToS` after the open
immersion. -/
theorem sourceBaseHom_comp_openImmersion (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Spec.map (CommRingCat.ofHom (𝒟.sourceBaseHom hσ)) ≫ 𝒟.openImmersion =
      σ.sourceToS := by
  rw [sourceBaseHom_eq]
  simp only [CommRingCat.ofHom_hom, Spec.map_preimage]
  exact 𝒟.sourceSpecHom_comp hσ

/-- `sourceBaseHom` is the unique ring map `Λ → A'` factoring `sourceToS`
through the open immersion. -/
theorem sourceBaseHom_unique (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) (f : 𝒟.base →+* σ.source)
    (hf : Spec.map (CommRingCat.ofHom f) ≫ 𝒟.openImmersion = σ.sourceToS) :
    f = 𝒟.sourceBaseHom hσ := by
  change f = (Spec.preimage (𝒟.sourceSpecHom hσ)).hom
  have hcat : (CommRingCat.ofHom f : CommRingCat.of 𝒟.base ⟶ CommRingCat.of σ.source) =
      Spec.preimage (𝒟.sourceSpecHom hσ) := by
    apply Spec.map_injective
    apply (cancel_mono 𝒟.openImmersion).1
    rw [Spec.map_preimage, 𝒟.sourceSpecHom_comp hσ]
    exact hf
  exact congrArg CommRingCat.Hom.hom hcat

/-- The composite `toCarrierOver ∘ sourceBaseHom` is `algebraMap Λ A`. -/
theorem sourceBaseHom_comp_toCarrierOver (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    (DeformationSituation.toCarrierOver hσ).comp (𝒟.sourceBaseHom hσ) =
      algebraMap 𝒟.base 𝒟.carrier := by
  have hσ' := hσ
  rcases σ with ⟨ξσ, sourceσ, extensionσ, toSσ, compσ⟩
  dsimp only [DeformationSituation.IsOver] at hσ'
  cases hσ'
  have hcat :
      (CommRingCat.ofHom ((DeformationSituation.toCarrierOver hσ).comp
        (𝒟.sourceBaseHom hσ)) : CommRingCat.of 𝒟.base ⟶ CommRingCat.of 𝒟.carrier) =
        CommRingCat.ofHom (algebraMap 𝒟.base 𝒟.carrier) := by
    apply Spec.map_injective
    apply (cancel_mono 𝒟.openImmersion).1
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    rw [Category.assoc, 𝒟.sourceBaseHom_comp_openImmersion hσ]
    change Spec.map (CommRingCat.ofHom extensionσ.hom) ≫ toSσ = _
    rw [compσ, 𝒟.factor]
  exact congrArg CommRingCat.Hom.hom hcat

/-- The `Λ`-algebra structure on `A'` determined by `sourceBaseHom`. -/
abbrev sourceBaseAlgebra (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) : Algebra 𝒟.base σ.source :=
  (𝒟.sourceBaseHom hσ).toAlgebra

/-- `sourceBaseAlgebra` is `toAlgebra` of `sourceBaseHom`. -/
theorem sourceBaseAlgebra_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.sourceBaseAlgebra hσ = (𝒟.sourceBaseHom hσ).toAlgebra :=
  rfl

private theorem sourceAlgHom_laws (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    ∀ r : 𝒟.base, DeformationSituation.toCarrierOver hσ
      (@algebraMap 𝒟.base σ.source _ _ (𝒟.sourceBaseAlgebra hσ) r) =
        algebraMap 𝒟.base 𝒟.carrier r := by
  intro r
  have h := congrArg (fun f : 𝒟.base →+* 𝒟.carrier => f r)
    (𝒟.sourceBaseHom_comp_toCarrierOver hσ)
  change DeformationSituation.toCarrierOver hσ (𝒟.sourceBaseHom hσ r) =
    algebraMap 𝒟.base 𝒟.carrier r
  exact h

/-- The Λ-algebra map of a deformation situation for its geometric source algebra. -/
abbrev sourceAlgHom (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    @AlgHom 𝒟.base σ.source 𝒟.carrier _ _ _ (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra :=
  @AlgHom.mk 𝒟.base σ.source 𝒟.carrier _ _ _ (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra
    (DeformationSituation.toCarrierOver hσ) (by exact sourceAlgHom_laws 𝒟 hσ)

/-- The geometric source algebra homomorphism has the transported extension map. -/
theorem sourceAlgHom_toRingHom (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    (@AlgHom.toRingHom 𝒟.base σ.source 𝒟.carrier _ _ _
      (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra (𝒟.sourceAlgHom hσ)) = DeformationSituation.toCarrierOver hσ :=
  rfl

/-- The `A'`-algebra structure on `A` induced by the stored square-zero map. -/
abbrev sourceAlgebra (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Algebra σ.source 𝒟.carrier :=
  (DeformationSituation.toCarrierOver hσ).toAlgebra

/-- `sourceAlgebra` is `toAlgebra` of `toCarrierOver`. -/
theorem sourceAlgebra_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.sourceAlgebra hσ = (DeformationSituation.toCarrierOver hσ).toAlgebra :=
  rfl

/-- The scalar tower `Λ → A' → A` determined by `sourceAlgHom`. -/
abbrev sourceTower (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    @IsScalarTower 𝒟.base σ.source 𝒟.carrier
      (𝒟.sourceBaseAlgebra hσ).toSMul (𝒟.sourceAlgebra hσ).toSMul _ :=
  @IsScalarTower.of_algHom 𝒟.base σ.source 𝒟.carrier _ _ _
    (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra (𝒟.sourceAlgHom hσ)

/-- The source scalar tower is induced by the geometric algebra homomorphism. -/
theorem sourceTower_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.sourceTower hσ =
      @IsScalarTower.of_algHom 𝒟.base σ.source 𝒟.carrier _ _ _
        (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra (𝒟.sourceAlgHom hσ) :=
  rfl

/-- The universal derivation of `kaehler` as a `Λ`-derivation on `A`. -/
def kaehlerDerivation (𝒟 : DualObstruction X) :
    𝒟.kaehler.Derivation 𝒟.baseHom :=
  CommRingCat.KaehlerDifferential.D 𝒟.baseHom

/-- `kaehlerDerivation` evaluates as the canonical differential map. -/
theorem kaehlerDerivation_apply (𝒟 : DualObstruction X) (a : 𝒟.carrier) :
    𝒟.kaehlerDerivation.d a = CommRingCat.KaehlerDifferential.d (f := 𝒟.baseHom) a :=
  rfl

private theorem toKaehlerChain_laws (𝒟 : DualObstruction X) :
    let d : (Algebra.naiveCotangent 𝒟.base 𝒟.carrier).X 0 → 𝒟.kaehler :=
      fun x : (Algebra.naiveCotangent 𝒟.base 𝒟.carrier).X 0 ↦
      ((Algebra.Generators.self 𝒟.base 𝒟.carrier).cotangentSpaceBasis.repr x).sum
        fun a c ↦ c • 𝒟.kaehlerDerivation.d a
    (∀ x y, d (x + y) = d x + d y) ∧
    (∀ (c : 𝒟.carrier) x, d (c • x) = c • d x) ∧
    (∀ (ha : ∀ x y, d (x + y) = d x + d y)
      (hs : ∀ (c : 𝒟.carrier) x, d (c • x) = c • d x),
      (Algebra.naiveCotangent 𝒟.base 𝒟.carrier).d 1 0 ≫
        ConcreteCategory.ofHom ({ toFun := d, map_add' := ha, map_smul' := hs } :
          (Algebra.naiveCotangent 𝒟.base 𝒟.carrier).X 0 →ₗ[𝒟.carrier] 𝒟.kaehler) = 0) :=
  by
    letI : Module 𝒟.base 𝒟.kaehler :=
      Module.compHom 𝒟.kaehler (algebraMap 𝒟.base 𝒟.carrier)
    letI : IsScalarTower 𝒟.base 𝒟.carrier 𝒟.kaehler :=
      IsScalarTower.of_compHom _ _ _
    let δ : Derivation 𝒟.base 𝒟.carrier 𝒟.kaehler :=
      { toFun := 𝒟.kaehlerDerivation.d
        map_add' := 𝒟.kaehlerDerivation.d_add
        map_smul' := fun r a ↦ by
          rw [Algebra.smul_def, 𝒟.kaehlerDerivation.d_mul]
          have h : 𝒟.kaehlerDerivation.d (algebraMap 𝒟.base 𝒟.carrier r) = 0 :=
            𝒟.kaehlerDerivation.d_map r
          rw [h, smul_zero, add_zero]
          rfl
        map_one_eq_zero' := by
          simpa using 𝒟.kaehlerDerivation.d_map 1
        leibniz' := 𝒟.kaehlerDerivation.d_mul }
    let G := Algebra.Generators.self 𝒟.base 𝒟.carrier
    let f := G.cotangentSpaceBasis.constr 𝒟.carrier 𝒟.kaehlerDerivation.d
    have hf : f = δ.liftKaehlerDifferential ∘ₗ G.toExtension.toKaehler := by
      apply G.cotangentSpaceBasis.ext
      intro a
      simp only [f, Module.Basis.constr_basis, LinearMap.comp_apply,
        Algebra.Generators.toKaehler_cotangentSpaceBasis,
        Derivation.liftKaehlerDifferential_comp_D]
      rfl
    have hfun (x) : f x = (G.cotangentSpaceBasis.repr x).sum
        (fun a c ↦ c • 𝒟.kaehlerDerivation.d a) :=
      G.cotangentSpaceBasis.constr_apply _ _ _
    have hzero (x : G.toExtension.Cotangent) :
        f (G.toExtension.cotangentComplex x) = 0 := by
      rw [hf, LinearMap.comp_apply,
        G.toExtension.exact_cotangentComplex_toKaehler.apply_apply_eq_zero,
        _root_.map_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      exact (hfun (x + y)).symm.trans
        ((f.map_add x y).trans (congrArg₂ (· + ·) (hfun x) (hfun y)))
    · intro c x
      exact (hfun (c • x)).symm.trans
        ((f.map_smul c x).trans (congrArg (c • ·) (hfun x)))
    · intro ha hs
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (G.cotangentSpaceBasis.repr (G.toExtension.cotangentComplex
        (Algebra.Extension.NaiveCotangent.liftEquiv G.toExtension x))).sum
          (fun a c ↦ c • 𝒟.kaehlerDerivation.d a) = 0
      exact (hfun _).symm.trans (hzero _)

/-- The canonical chain map `NL{A⁄Λ} ⟶ Ω{A⁄Λ}[0]`. -/
def toKaehlerChain (𝒟 : DualObstruction X) :
    Algebra.naiveCotangent 𝒟.base 𝒟.carrier ⟶
      (ChainComplex.single₀ (ModuleCat.{u} 𝒟.carrier)).obj 𝒟.kaehler :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨ConcreteCategory.ofHom
      { toFun := fun x ↦
          ((Algebra.Generators.self 𝒟.base 𝒟.carrier).cotangentSpaceBasis.repr x).sum
            fun a c ↦ c • 𝒟.kaehlerDerivation.d a
        map_add' := by exact (toKaehlerChain_laws 𝒟).1
        map_smul' := by exact (toKaehlerChain_laws 𝒟).2.1 },
      (by exact (toKaehlerChain_laws 𝒟).2.2 (toKaehlerChain_laws 𝒟).1 (toKaehlerChain_laws 𝒟).2.1)⟩

/-- `toKaehlerChain` is the unique chain map induced by `toKaehler` in degree
zero. -/
theorem toKaehlerChain_eq (𝒟 : DualObstruction X) :
    𝒟.toKaehlerChain =
      (ChainComplex.toSingle₀Equiv _ _).symm
        ⟨ConcreteCategory.ofHom
          { toFun := fun x ↦
              ((Algebra.Generators.self 𝒟.base 𝒟.carrier).cotangentSpaceBasis.repr x).sum
                fun a c ↦ c • 𝒟.kaehlerDerivation.d a
            map_add' := by exact (toKaehlerChain_laws 𝒟).1
            map_smul' := by exact (toKaehlerChain_laws 𝒟).2.1 },
          (by exact (toKaehlerChain_laws 𝒟).2.2 (toKaehlerChain_laws 𝒟).1 (toKaehlerChain_laws 𝒟).2.1)⟩ :=
  rfl

/-- Comparison of the unbundled Kähler module `Ω{A⁄Λ}` with `CommRingCat.KaehlerDifferential` of the
bundled algebra map `baseHom`. -/
def kaehlerCompare (𝒟 : DualObstruction X) :
    ModuleCat.of 𝒟.carrier Ω[𝒟.carrier ⁄ 𝒟.base] ⟶ 𝒟.kaehler :=
  by
    let differentials (a : Algebra 𝒟.base 𝒟.carrier) : ModuleCat.{u} 𝒟.carrier :=
      @ModuleCat.of 𝒟.carrier _ (@KaehlerDifferential 𝒟.base 𝒟.carrier _ _ a)
        inferInstance
        (@KaehlerDifferential.module' 𝒟.base 𝒟.carrier _ _ a 𝒟.carrier _
          (Algebra.id 𝒟.carrier)
          ⟨fun r s t ↦ by
            simp only [a.smul_def']
            exact mul_left_comm _ _ _⟩)
    have h : 𝒟.baseHom.hom.toAlgebra = 𝒟.algebra := toAlgebra_algebraMap
    exact eqToHom (congrArg differentials h.symm)

/-- The self-presentation augmentation `d ≫ toKaehler` vanishes. -/
theorem toKaehler_comp_d (𝒟 : DualObstruction X) :
    (Algebra.naiveCotangent 𝒟.base 𝒟.carrier).d 1 0 ≫
      ModuleCat.ofHom
        (Algebra.Generators.self 𝒟.base 𝒟.carrier).toExtension.toKaehler = 0 :=
  Algebra.Extension.NaiveCotangent.toKaehler_comp_d
    (Algebra.Generators.self 𝒟.base 𝒟.carrier).toExtension

/-- The derived morphism `NL{A⁄Λ} ⟶ Ω{A⁄Λ}` in `D(A)`, as the self-presentation
augmentation `Extension.toKaehler` transported to `CommRingCat.KaehlerDifferential`. -/
def toKaehler (𝒟 : DualObstruction X) :
    Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier ⟶ ModuleCat.single0 𝒟.kaehler :=
  DerivedCategory.Q.map
    (extendMap
        ((ChainComplex.toSingle₀Equiv (Algebra.naiveCotangent 𝒟.base 𝒟.carrier)
            (ModuleCat.of 𝒟.carrier Ω[𝒟.carrier ⁄ 𝒟.base])).symm
          ⟨ModuleCat.ofHom
            (Algebra.Generators.self 𝒟.base 𝒟.carrier).toExtension.toKaehler,
            𝒟.toKaehler_comp_d⟩)
        embeddingDownNat ≫
      (extendSingleIso embeddingDownNat
        (ModuleCat.of 𝒟.carrier Ω[𝒟.carrier ⁄ 𝒟.base])
        (0 : ℕ) (0 : ℤ) rfl).hom) ≫
    (DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map 𝒟.kaehlerCompare

/-- `toKaehler` is the self-presentation `Extension.toKaehler` followed by
`kaehlerCompare`. -/
theorem toKaehler_eq (𝒟 : DualObstruction X) :
    𝒟.toKaehler =
      DerivedCategory.Q.map
        (extendMap
            ((ChainComplex.toSingle₀Equiv (Algebra.naiveCotangent 𝒟.base 𝒟.carrier)
                (ModuleCat.of 𝒟.carrier Ω[𝒟.carrier ⁄ 𝒟.base])).symm
              ⟨ModuleCat.ofHom
                (Algebra.Generators.self 𝒟.base 𝒟.carrier).toExtension.toKaehler,
                𝒟.toKaehler_comp_d⟩)
            embeddingDownNat ≫
          (extendSingleIso embeddingDownNat
            (ModuleCat.of 𝒟.carrier Ω[𝒟.carrier ⁄ 𝒟.base])
            (0 : ℕ) (0 : ℤ) rfl).hom) ≫
        (DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map 𝒟.kaehlerCompare :=
  rfl

/-- The structure map `A' → A` of a deformation situation over `𝒟` is
surjective. -/
theorem algebraMap_source_surjective (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Function.Surjective (@algebraMap σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ)) :=
  letI := 𝒟.sourceAlgebra hσ
  (DeformationSituation.toCarrierOverMap hσ).property.surjective

/-- The empty-generator presentation of the stored square-zero surjection `A' → A`. -/
def surjectiveGenerators (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    @Algebra.Generators σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) :=
  @Algebra.Generators.ofSurjectiveAlgebraMap σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ)
    (𝒟.algebraMap_source_surjective hσ)

/-- `surjectiveGenerators` is `ofSurjectiveAlgebraMap` of `sourceAlgebra`. -/
theorem surjectiveGenerators_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.surjectiveGenerators hσ =
      @Algebra.Generators.ofSurjectiveAlgebraMap σ.source 𝒟.carrier _ _
        (𝒟.sourceAlgebra hσ) (𝒟.algebraMap_source_surjective hσ) :=
  rfl

/-- The naive cotangent complex of `A' → A` for the stored square-zero algebra
structure. -/
abbrev naiveCotangentOver (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    ChainComplex (ModuleCat.{u} 𝒟.carrier) ℕ :=
  @Algebra.naiveCotangent σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ)

/-- `naiveCotangentOver` is the self-presentation complex of `sourceAlgebra`. -/
theorem naiveCotangentOver_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.naiveCotangentOver hσ =
      @Algebra.naiveCotangent σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ) :=
  rfl

/-- The empty-generator naive cotangent complex of the stored square-zero
surjection. -/
abbrev surjectiveComplex (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    ChainComplex (ModuleCat.{u} 𝒟.carrier) ℕ :=
  @Algebra.Extension.NaiveCotangent.complex σ.source 𝒟.carrier _ _
    (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))

/-- `surjectiveComplex` is the presentation complex of `surjectiveGenerators`. -/
theorem surjectiveComplex_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.surjectiveComplex hσ =
      @Algebra.Extension.NaiveCotangent.complex σ.source 𝒟.carrier _ _
    (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ)) :=
  rfl

/-- The lifted conormal module, bundled as the degree-one term of the empty-generator complex. -/
abbrev surjectiveLiftModule (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) : ModuleCat.{u} 𝒟.carrier :=
  (𝒟.surjectiveComplex hσ).X 1

/-- The carrier of the lifted conormal module. -/
abbrev surjectiveLift (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) : Type u :=
  𝒟.surjectiveLiftModule hσ

/-- The lifted conormal carrier is the lifted conormal of the empty-generator presentation. -/
theorem surjectiveLift_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.surjectiveLift hσ =
      @Algebra.Extension.NaiveCotangent.Lift σ.source 𝒟.carrier _ _
        (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ)) :=
  rfl

/-- Presentation homotopy from the canonical naive cotangent complex of
`A' → A` to the empty-generator complex. -/
def toSurjectiveHomotopy (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    HomotopyEquiv (𝒟.naiveCotangentOver hσ) (𝒟.surjectiveComplex hσ) :=
  @Algebra.Extension.NaiveCotangent.generatorsHomotopyEquiv σ.source 𝒟.carrier _ _
    (𝒟.sourceAlgebra hσ) _ _
    (@Algebra.Generators.self σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ))
    (𝒟.surjectiveGenerators hσ)

/-- `toSurjectiveHomotopy` is `generatorsHomotopyEquiv` onto the empty-generator
presentation. -/
theorem toSurjectiveHomotopy_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.toSurjectiveHomotopy hσ =
      @Algebra.Extension.NaiveCotangent.generatorsHomotopyEquiv σ.source 𝒟.carrier _ _
    (𝒟.sourceAlgebra hσ) _ _
        (@Algebra.Generators.self σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ))
        (𝒟.surjectiveGenerators hσ) :=
  rfl

private theorem toConormalHomotopy_laws (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Subsingleton ((𝒟.surjectiveComplex hσ).X 0) := by
  letI := 𝒟.sourceAlgebra hσ
  let G := 𝒟.surjectiveGenerators hσ
  change Subsingleton ((Algebra.Extension.NaiveCotangent.complex G.toExtension).X 0)
  change Subsingleton (ModuleCat.of 𝒟.carrier G.toExtension.CotangentSpace)
  exact G.cotangentSpaceBasis.repr.subsingleton

/-- Concentration homotopy of the empty-generator presentation onto the conormal
in chain-complex degree one. -/
def toConormalHomotopy (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    HomotopyEquiv (𝒟.surjectiveComplex hσ)
      ((HomologicalComplex.single (ModuleCat.{u} 𝒟.carrier) (down ℕ) 1).obj
        (𝒟.surjectiveLiftModule hσ)) :=
  @Algebra.Extension.NaiveCotangent.homotopyEquivSingleOneOfSubsingleton
    σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ)
    (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))
    (by exact toConormalHomotopy_laws 𝒟 hσ)

/-- `toConormalHomotopy` is the subsingleton cotangent-space concentration. -/
theorem toConormalHomotopy_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.toConormalHomotopy hσ =
      @Algebra.Extension.NaiveCotangent.homotopyEquivSingleOneOfSubsingleton
    σ.source 𝒟.carrier _ _ (𝒟.sourceAlgebra hσ)
        (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))
        (by exact toConormalHomotopy_laws 𝒟 hσ) :=
  rfl

/-- The composite homotopy `NL{A⁄A'} ≃ I[1]` of a square-zero surjection. -/
def toKernelHomotopy (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    HomotopyEquiv (𝒟.naiveCotangentOver hσ)
      ((HomologicalComplex.single (ModuleCat.{u} 𝒟.carrier) (down ℕ) 1).obj
        (𝒟.surjectiveLiftModule hσ)) :=
  (𝒟.toSurjectiveHomotopy hσ).trans (𝒟.toConormalHomotopy hσ)

/-- `toKernelHomotopy` composes presentation independence with concentration. -/
theorem toKernelHomotopy_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.toKernelHomotopy hσ =
      (𝒟.toSurjectiveHomotopy hσ).trans (𝒟.toConormalHomotopy hσ) :=
  rfl

/-- The empty-generator presentation of a square-zero surjection also has
square-zero kernel. -/
private theorem surjectiveGenerators_ker_sq_eq_bot (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    letI := 𝒟.sourceAlgebra hσ
    (𝒟.surjectiveGenerators hσ).toExtension.ker ^ 2 = ⊥ := by
  letI := 𝒟.sourceAlgebra hσ
  letI := DeformationSituation.toCarrierOver_isSquareZero hσ
  apply le_antisymm ?_ bot_le
  rw [pow_two, Ideal.mul_le]
  intro p hp q hq
  obtain ⟨a, rfl⟩ := MvPolynomial.C_surjective PEmpty p
  obtain ⟨b, rfl⟩ := MvPolynomial.C_surjective PEmpty q
  have ha : DeformationSituation.toCarrierOver hσ a = 0 := by
    change aeval _ (C a) = 0 at hp
    simpa only [aeval_C, sourceAlgebra, RingHom.algebraMap_toAlgebra, RingHom.mem_ker, constantCoeff_eq] using hp
  have hb : DeformationSituation.toCarrierOver hσ b = 0 := by
    change aeval _ (C b) = 0 at hq
    simpa only [aeval_C, sourceAlgebra, RingHom.algebraMap_toAlgebra, RingHom.mem_ker, constantCoeff_eq] using hq
  have hab : a * b = 0 := by
    have hm := Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha) (RingHom.mem_ker.mpr hb)
    rw [← pow_two, RingHom.IsSquareZeroExtension.ker_sq_eq_bot] at hm
    exact hm
  change C a * C b = 0
  exact (MvPolynomial.C_mul (σ := PEmpty.{u + 1}) (a := a) (a' := b)).symm.trans (by rw [hab, MvPolynomial.C_0]; rfl)

/-- No representative is lost on passing to the conormal of the
empty-generator square-zero presentation. -/
private theorem surjectiveGenerators_cotangent_mk_injective (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    letI := 𝒟.sourceAlgebra hσ
    Function.Injective (Algebra.Extension.Cotangent.mk
      (P := (𝒟.surjectiveGenerators hσ).toExtension)) := by
  letI := 𝒟.sourceAlgebra hσ
  intro p q hpq
  apply Subtype.ext
  have hm := (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem p q).mp hpq
  rw [surjectiveGenerators_ker_sq_eq_bot 𝒟 hσ] at hm
  exact sub_eq_zero.mp hm

/-- Multiplication of a square-zero kernel element by any lift computes
the target-ring scalar action. -/
private theorem kernelModule_smul_val_of_lift
    {A' A : Type u} [CommRing A'] [CommRing A]
    (π : A' →+* A) [hπ : π.IsSquareZeroExtension]
    (c : A) (a : A') (ha : π a = c) (x : kernelModule π) :
    (c • x).val = a * x.val := by
  let e := RingHom.quotientKerEquivOfSurjective hπ.surjective
  let q := e.symm c
  have hq : π (Quotient.out q) = c := by
    change e (Ideal.Quotient.mk _ (Quotient.out q)) = c
    rw [Ideal.Quotient.mk_out]
    exact e.apply_symm_apply c
  have hm : Quotient.out q - a ∈ RingHom.ker π := by
    rw [RingHom.mem_ker, _root_.map_sub, hq, ha, sub_self]
  have hz : (Quotient.out q - a) * x.val = 0 := by
    have h := Ideal.mul_mem_mul hm x.property
    rw [← pow_two, hπ.ker_sq_eq_bot] at h
    exact h
  change Quotient.out q * x.val = a * x.val
  exact sub_eq_zero.mp (by simpa only [sub_mul] using hz)

private theorem conormalToKernelLinear_laws (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    let v : 𝒟.surjectiveLift hσ → σ.source := fun l ↦ constantCoeff
      (Function.surjInv (@Algebra.Extension.Cotangent.mk_surjective σ.source 𝒟.carrier _ _
          (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ)))
        ((@Algebra.Extension.NaiveCotangent.liftEquiv σ.source 𝒟.carrier _ _
          (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))) l)).1
    (∀ x, v x ∈ RingHom.ker (DeformationSituation.toCarrierOver hσ)) ∧
    (∀ (hm : ∀ x, v x ∈ RingHom.ker (DeformationSituation.toCarrierOver hσ)),
      (∀ x y, (⟨v (x + y), hm (x + y)⟩ : kernelModule (DeformationSituation.toCarrierOver hσ)) =
        ⟨v x, hm x⟩ + ⟨v y, hm y⟩) ∧
      (∀ (c : 𝒟.carrier) x, (⟨v (c • x), hm (c • x)⟩ : kernelModule (DeformationSituation.toCarrierOver hσ)) =
        c • (⟨v x, hm x⟩ : kernelModule (DeformationSituation.toCarrierOver hσ)))) :=
  by
    letI := 𝒟.sourceAlgebra hσ
    letI := DeformationSituation.toCarrierOver_isSquareZero hσ
    let P := (𝒟.surjectiveGenerators hσ).toExtension
    let E := Algebra.Extension.NaiveCotangent.liftEquiv P
    let j : 𝒟.surjectiveLift hσ → P.ker := fun l ↦
      Function.surjInv Algebra.Extension.Cotangent.mk_surjective (E l)
    have hj (l) : Algebra.Extension.Cotangent.mk (j l) = E l :=
      Function.surjInv_eq Algebra.Extension.Cotangent.mk_surjective (E l)
    have hinj := surjectiveGenerators_cotangent_mk_injective 𝒟 hσ
    have hmem (l) : constantCoeff (j l).1 ∈
        RingHom.ker (DeformationSituation.toCarrierOver hσ) := by
      have hp := (j l).2
      change aeval _ (j l).1 = 0 at hp
      rw [MvPolynomial.eq_C_of_isEmpty (j l).1] at hp
      simpa only [aeval_C, sourceAlgebra, RingHom.algebraMap_toAlgebra, RingHom.mem_ker, constantCoeff_eq] using hp
    change (∀ l, constantCoeff (j l).1 ∈ _) ∧ _
    refine ⟨hmem, ?_⟩
    intro hm
    constructor
    · intro x y
      apply Subtype.ext
      have hrep : j (x + y) = j x + j y := by
        apply hinj
        rw [_root_.map_add, hj, hj, hj]
        exact E.map_add x y
      change constantCoeff (j (x + y)).1 =
        constantCoeff (j x).1 + constantCoeff (j y).1
      rw [hrep]
      exact _root_.map_add constantCoeff _ _
    · intro c x
      apply Subtype.ext
      have hrep : j (c • x) = P.σ c • j x := by
        apply hinj
        rw [_root_.map_smul, hj, hj]
        change c • E x = (algebraMap P.Ring 𝒟.carrier (P.σ c)) • E x
        rw [P.algebraMap_σ]
      change constantCoeff (j (c • x)).1 =
        (c • (⟨constantCoeff (j x).1, hm x⟩ :
          kernelModule (DeformationSituation.toCarrierOver hσ))).val
      rw [hrep]
      have hlift : DeformationSituation.toCarrierOver hσ
          (constantCoeff (P.σ c)) = c := by
        have h := P.algebraMap_σ c
        change aeval _ (P.σ c) = c at h
        rw [MvPolynomial.eq_C_of_isEmpty (P.σ c)] at h
        simpa only [aeval_C, sourceAlgebra, RingHom.algebraMap_toAlgebra, RingHom.mem_ker, constantCoeff_eq] using h
      rw [kernelModule_smul_val_of_lift _ c _ hlift]
      change constantCoeff (P.σ c * (j x).1) = _
      exact _root_.map_mul constantCoeff _ _

/-- Linear comparison from the lifted conormal of the stored surjection to the
kernel of `toCarrierOver`, via `liftEquiv` and the square-zero identification
`I ⧸ I² ≃ I`. -/
def conormalToKernelLinear (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.surjectiveLift hσ →ₗ[𝒟.carrier]
      kernelModule (DeformationSituation.toCarrierOver hσ) :=
  { toFun := fun l ↦
      ⟨constantCoeff
          (Function.surjInv (@Algebra.Extension.Cotangent.mk_surjective σ.source 𝒟.carrier _ _
          (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ)))
            ((@Algebra.Extension.NaiveCotangent.liftEquiv σ.source 𝒟.carrier _ _
      (𝒟.sourceAlgebra hσ)
                (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))) l)).1,
        (by exact (conormalToKernelLinear_laws 𝒟 hσ).1 _)⟩
    map_add' := by exact ((conormalToKernelLinear_laws 𝒟 hσ).2 (conormalToKernelLinear_laws 𝒟 hσ).1).1
    map_smul' := by exact ((conormalToKernelLinear_laws 𝒟 hσ).2 (conormalToKernelLinear_laws 𝒟 hσ).1).2 }

/-- `conormalToKernelLinear` evaluates a cotangent representative in the kernel
of `toCarrierOver`. -/
theorem conormalToKernelLinear_apply (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) (l : 𝒟.surjectiveLift hσ) :
    (𝒟.conormalToKernelLinear hσ l).1 =
      constantCoeff
        (Function.surjInv (@Algebra.Extension.Cotangent.mk_surjective σ.source 𝒟.carrier _ _
          (𝒟.sourceAlgebra hσ) (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ)))
          ((@Algebra.Extension.NaiveCotangent.liftEquiv σ.source 𝒟.carrier _ _
      (𝒟.sourceAlgebra hσ)
              (@Algebra.Generators.toExtension σ.source 𝒟.carrier PEmpty.{u + 1} _ _ (𝒟.sourceAlgebra hσ) (𝒟.surjectiveGenerators hσ))) l)).1 :=
  rfl

/-- The square-zero comparison sends the class of every kernel representative
to its constant coefficient, independently of the representative selected by `surjInv`. -/
theorem conormalToKernelLinear_mk (𝒟 : DualObstruction X)
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    letI := 𝒟.sourceAlgebra hσ
    ∀ p : (𝒟.surjectiveGenerators hσ).toExtension.ker,
      (𝒟.conormalToKernelLinear hσ
        ((Algebra.Extension.NaiveCotangent.liftEquiv
          (𝒟.surjectiveGenerators hσ).toExtension).symm
            (Algebra.Extension.Cotangent.mk p))).1 = constantCoeff p.1 :=
  by
    letI := 𝒟.sourceAlgebra hσ
    intro p
    change constantCoeff
      (Function.surjInv Algebra.Extension.Cotangent.mk_surjective
        ((Algebra.Extension.NaiveCotangent.liftEquiv
          (𝒟.surjectiveGenerators hσ).toExtension)
          ((Algebra.Extension.NaiveCotangent.liftEquiv
            (𝒟.surjectiveGenerators hσ).toExtension).symm
              (Algebra.Extension.Cotangent.mk p)))).1 = constantCoeff p.1
    rw [LinearEquiv.apply_symm_apply]
    rw [Function.leftInverse_surjInv
      ⟨surjectiveGenerators_cotangent_mk_injective 𝒟 hσ,
        Algebra.Extension.Cotangent.mk_surjective⟩]

private theorem conormalToKernel_laws (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    let v : 𝒟.surjectiveLift hσ → σ.source := fun l ↦ (𝒟.conormalToKernelLinear hσ l).1
    (∀ x, v x ∈ RingHom.ker σ.toCarrier) ∧
    (∀ (hm : ∀ x, v x ∈ RingHom.ker σ.toCarrier),
      (∀ x y, (⟨v (x + y), hm (x + y)⟩ : DeformationSituation.kernelOver hσ) =
        ⟨v x, hm x⟩ + ⟨v y, hm y⟩) ∧
      (∀ (c : 𝒟.carrier) x, (⟨v (c • x), hm (c • x)⟩ : DeformationSituation.kernelOver hσ) =
        @SMul.smul 𝒟.carrier (DeformationSituation.kernelOver hσ)
          (DeformationSituation.kernelOver hσ).isModule.toSMul c ⟨v x, hm x⟩)) := by
  have hlin := conormalToKernelLinear_laws 𝒟 hσ
  rcases σ with ⟨ξσ, sourceσ, extensionσ, toSσ, compσ⟩
  dsimp only [DeformationSituation.IsOver] at hσ
  cases hσ
  dsimp [conormalToKernelLinear]
  constructor
  · intro x
    exact hlin.1 x
  · intro hm
    constructor
    · intro x y
      exact (hlin.2 hlin.1).1 x y
    · intro c x
      exact (hlin.2 hlin.1).2 c x

/-- The `A`-linear comparison from the concentrated conormal module to
`kernelOver`, identifying `ULift` of `Ideal.Cotangent (ker toCarrier)` with the
kernel since `(ker)² = 0`, transported along `liftEquiv`. -/
def conormalToKernel (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.surjectiveLiftModule hσ ⟶
      DeformationSituation.kernelOver hσ :=
  ConcreteCategory.ofHom
    { toFun := fun l ↦ ⟨(𝒟.conormalToKernelLinear hσ l).1, (by exact (conormalToKernel_laws 𝒟 hσ).1 _)⟩
      map_add' := by exact ((conormalToKernel_laws 𝒟 hσ).2 (conormalToKernel_laws 𝒟 hσ).1).1
      map_smul' := by exact ((conormalToKernel_laws 𝒟 hσ).2 (conormalToKernel_laws 𝒟 hσ).1).2 }

/-- `conormalToKernel` keeps the underlying kernel element of the square-zero
identification. -/
theorem conormalToKernel_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec)
    (l : 𝒟.surjectiveLift hσ) :
    (𝒟.conormalToKernel hσ l).1 = (𝒟.conormalToKernelLinear hσ l).1 :=
  rfl

/-- The derived morphism `NL{A⁄Λ} ⟶ I⟦1⟧` of a deformation situation over `𝒟`. -/
def toKernelShift (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier ⟶
      ((ModuleCat.single0 (DeformationSituation.kernelOver hσ))⟦(1 : ℤ)⟧) :=
  @Algebra.NaiveCotangent.naiveCotangentMap 𝒟.base σ.source 𝒟.carrier _ _ _
    (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra (𝒟.sourceAlgHom hσ) ≫
    DerivedCategory.Q.map
      (extendMap (𝒟.toKernelHomotopy hσ).hom embeddingDownNat) ≫
    DerivedCategory.Q.map
      (extendSingleIso embeddingDownNat
        (𝒟.surjectiveLiftModule hσ)
        (1 : ℕ) (-1 : ℤ) rfl).hom ≫
    (DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) (-1)).map
      (𝒟.conormalToKernel hσ) ≫
    ((DerivedCategory.singleFunctors (ModuleCat 𝒟.carrier)).shiftIso
      (1 : ℤ) (-1) 0 (add_neg_cancel (1 : ℤ))).inv.app
      (DeformationSituation.kernelOver hσ)

/-- `toKernelShift` is `naiveCotangentMap` of `sourceAlgHom` followed by
concentration onto `I⟦1⟧`. -/
theorem toKernelShift_eq (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.toKernelShift hσ =
      @Algebra.NaiveCotangent.naiveCotangentMap 𝒟.base σ.source 𝒟.carrier _ _ _
    (𝒟.sourceBaseAlgebra hσ) 𝒟.algebra (𝒟.sourceAlgHom hσ) ≫
        DerivedCategory.Q.map
          (extendMap (𝒟.toKernelHomotopy hσ).hom embeddingDownNat) ≫
        DerivedCategory.Q.map
          (extendSingleIso embeddingDownNat
            (𝒟.surjectiveLiftModule hσ)
            (1 : ℕ) (-1 : ℤ) rfl).hom ≫
        (DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) (-1)).map
          (𝒟.conormalToKernel hσ) ≫
        ((DerivedCategory.singleFunctors (ModuleCat 𝒟.carrier)).shiftIso
          (1 : ℤ) (-1) 0 (add_neg_cancel (1 : ℤ))).inv.app
          (DeformationSituation.kernelOver hσ) :=
  rfl

/-- Evaluation `ξ_{A'}` of a class in `H¹(K ⊗^L NL{A⁄Λ})` on a deformation
situation, along the stored square-zero thickening. -/
def evalExtension (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier))
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    (homologyTensor 𝒟.complex 2).obj (DeformationSituation.kernelOver hσ) :=
  ((DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 0).shiftIso
      (1 : ℤ) 1 2 rfl).hom.app
    ((DerivedCategory.derivedTensorProduct (DerivedCategory.Q.obj 𝒟.complex)).obj
      (ModuleCat.single0 (DeformationSituation.kernelOver hσ)))
    ((DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 1).map
      (((DerivedCategory.derivedTensorProduct
            (DerivedCategory.Q.obj 𝒟.complex)).map (𝒟.toKernelShift hσ)) ≫
        ((derivedTensorProduct_commShift
            (DerivedCategory.Q.obj 𝒟.complex)).commShiftIso (1 : ℤ)).hom.app
          (ModuleCat.single0 (DeformationSituation.kernelOver hσ)))
      ξ)

/-- `evalExtension` is homology of derived tensor with `toKernelShift`,
identified with `H²(K ⊗^L I)`. -/
theorem evalExtension_eq (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier))
    {σ : DeformationSituation X} (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    𝒟.evalExtension ξ hσ =
      ((DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 0).shiftIso
          (1 : ℤ) 1 2 rfl).hom.app
        ((DerivedCategory.derivedTensorProduct (DerivedCategory.Q.obj 𝒟.complex)).obj
          (ModuleCat.single0 (DeformationSituation.kernelOver hσ)))
        ((DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 1).map
          (((DerivedCategory.derivedTensorProduct
                (DerivedCategory.Q.obj 𝒟.complex)).map (𝒟.toKernelShift hσ)) ≫
            ((derivedTensorProduct_commShift
                (DerivedCategory.Q.obj 𝒟.complex)).commShiftIso (1 : ℤ)).hom.app
              (ModuleCat.single0 (DeformationSituation.kernelOver hσ)))
          ξ) :=
  rfl

/-- Evaluation `ξ_can` of a class in `H¹(K ⊗^L NL{A⁄Λ})` along `NL{A⁄Λ} ⟶ Ω{A⁄Λ}`. -/
def evalKaehler (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier)) :
    (homologyTensor 𝒟.complex 1).obj 𝒟.kaehler :=
  (DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 1).map
    ((DerivedCategory.derivedTensorProduct
        (DerivedCategory.Q.obj 𝒟.complex)).map 𝒟.toKaehler)
    ξ

/-- `evalKaehler` is homology of derived tensor with `toKaehler`. -/
theorem evalKaehler_eq (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier)) :
    𝒟.evalKaehler ξ =
      (DerivedCategory.homologyFunctor (ModuleCat 𝒟.carrier) 1).map
        ((DerivedCategory.derivedTensorProduct
            (DerivedCategory.Q.obj 𝒟.complex)).map 𝒟.toKaehler)
        ξ :=
  rfl

/-- The connecting map `∂ : H¹(K ⊗^L I₁) ⟶ H²(K ⊗^L I₃)` of a short exact
sequence of kernels. -/
def connecting (𝒟 : DualObstruction X) {sc : ShortComplex (ModuleCat.{u} 𝒟.carrier)}
    (hsc : sc.ShortExact) :
    (homologyTensor 𝒟.complex 1).obj sc.X₃ ⟶
      (homologyTensor 𝒟.complex 2).obj sc.X₁ :=
  DerivedCategory.HomologySequence.δ
    (CategoryTheory.Pretriangulated.Triangle.mk
      ((DerivedCategory.derivedTensorProduct
          (DerivedCategory.Q.obj 𝒟.complex)).map
        ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map sc.f))
      ((DerivedCategory.derivedTensorProduct
          (DerivedCategory.Q.obj 𝒟.complex)).map
        ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map sc.g))
      (((DerivedCategory.derivedTensorProduct
            (DerivedCategory.Q.obj 𝒟.complex)).map hsc.singleδ) ≫
        ((derivedTensorProduct_commShift
            (DerivedCategory.Q.obj 𝒟.complex)).commShiftIso (1 : ℤ)).hom.app
          ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).obj sc.X₁)))
    1 2

/-- `connecting` is the homology connecting map of derived tensor with the
single triangle of the kernel sequence. -/
theorem connecting_eq (𝒟 : DualObstruction X)
    {sc : ShortComplex (ModuleCat.{u} 𝒟.carrier)} (hsc : sc.ShortExact) :
    𝒟.connecting hsc =
      DerivedCategory.HomologySequence.δ
        (CategoryTheory.Pretriangulated.Triangle.mk
          ((DerivedCategory.derivedTensorProduct
              (DerivedCategory.Q.obj 𝒟.complex)).map
            ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map sc.f))
          ((DerivedCategory.derivedTensorProduct
              (DerivedCategory.Q.obj 𝒟.complex)).map
            ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).map sc.g))
          (((DerivedCategory.derivedTensorProduct
                (DerivedCategory.Q.obj 𝒟.complex)).map hsc.singleδ) ≫
            ((derivedTensorProduct_commShift
                (DerivedCategory.Q.obj 𝒟.complex)).commShiftIso (1 : ℤ)).hom.app
              ((DerivedCategory.singleFunctor (ModuleCat 𝒟.carrier) 0).obj sc.X₁)))
        1 2 :=
  rfl

/-- The kernel sequence `I₃ → I₂ → I₁` of a composable pair of morphisms of
deformation situations over `𝒟`. -/
def kernelShortComplex (𝒟 : DualObstruction X)
    {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    ShortComplex (ModuleCat.{u} 𝒟.carrier) where
  X₁ := DeformationSituation.kernelOver h3
  X₂ := DeformationSituation.kernelOver h2
  X₃ := DeformationSituation.kernelOver h1
  f := DeformationSituation.kernelMapOver h3 h2 f32 hf32
  g := DeformationSituation.kernelMapOver h2 h1 f21 hf21
  zero := DeformationSituation.kernelMapOver_comp_eq_zero h1 h2 h3 f21 f32 hf21 hf32 hses

/-- `kernelShortComplex` is the kernel sequence of `f32` and `f21`. -/
theorem kernelShortComplex_eq (𝒟 : DualObstruction X)
    {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    𝒟.kernelShortComplex h1 h2 h3 f21 f32 hf21 hf32 hses =
      ShortComplex.mk
        (DeformationSituation.kernelMapOver h3 h2 f32 hf32)
        (DeformationSituation.kernelMapOver h2 h1 f21 hf21)
        (DeformationSituation.kernelMapOver_comp_eq_zero h1 h2 h3 f21 f32 hf21 hf32 hses) :=
  rfl

/-- Canonical identification `A₁' ≃ A[I₁]` of the first thickening in a short
exact sequence of deformation situations over `𝒟`. -/
def firstThickenIso (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :=
  trivSqZeroIso
    (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
    (DeformationSituation.sourceHomOver h3 h2 f32 hf32)

/-- `firstThickenIso` is `trivSqZeroIso` of the transported source maps. -/
theorem firstThickenIso_eq (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    𝒟.firstThickenIso h1 h2 h3 f21 f32 hf21 hf32 hses =
      trivSqZeroIso
        (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
        (DeformationSituation.sourceHomOver h3 h2 f32 hf32) :=
  rfl

private theorem kernelOverHom_laws (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    let v : kernelModule (DeformationSituation.toCarrierOver hσ) → σ.source := fun i ↦ i.val
    (∀ x, v x ∈ RingHom.ker σ.toCarrier) ∧
    (∀ (hm : ∀ x, v x ∈ RingHom.ker σ.toCarrier),
      (∀ x y, (⟨v (x + y), hm (x + y)⟩ : DeformationSituation.kernelOver hσ) =
        ⟨v x, hm x⟩ + ⟨v y, hm y⟩) ∧
      (∀ (c : 𝒟.carrier) x, (⟨v (c • x), hm (c • x)⟩ : DeformationSituation.kernelOver hσ) =
        @SMul.smul 𝒟.carrier (DeformationSituation.kernelOver hσ)
          (DeformationSituation.kernelOver hσ).isModule.toSMul c ⟨v x, hm x⟩)) := by
  rcases σ with ⟨ξσ, sourceσ, extensionσ, toSσ, compσ⟩
  dsimp only [DeformationSituation.IsOver] at hσ
  cases hσ
  dsimp
  constructor
  · intro x
    exact x.2
  · intro hm
    constructor
    · intro x y
      rfl
    · intro c x
      rfl

/-- The `A`-linear comparison from the kernel of `toCarrierOver` to `kernelOver`. -/
def kernelOverHom (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) :
    ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver hσ)) ⟶
      DeformationSituation.kernelOver hσ :=
  ConcreteCategory.ofHom
    { toFun := fun i ↦ ⟨i.val, (by exact (kernelOverHom_laws 𝒟 hσ).1 _)⟩
      map_add' := by exact ((kernelOverHom_laws 𝒟 hσ).2 (kernelOverHom_laws 𝒟 hσ).1).1
      map_smul' := by exact ((kernelOverHom_laws 𝒟 hσ).2 (kernelOverHom_laws 𝒟 hσ).1).2 }

/-- `kernelOverHom` keeps the underlying kernel element. -/
theorem kernelOverHom_apply (𝒟 : DualObstruction X) {σ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec)
    (i : kernelModule (DeformationSituation.toCarrierOver hσ)) :
    𝒟.kernelOverHom hσ i = ⟨i.val, (by exact (kernelOverHom_laws 𝒟 hσ).1 i)⟩ :=
  rfl

private theorem firstThickenToTrivial_laws (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    let f := (𝒟.firstThickenIso h1 h2 h3 f21 f32 hf21 hf32 hses).toFun
    f 1 = 1 ∧ (∀ x y, f (x * y) = f x * f y) ∧
      f 0 = 0 ∧ (∀ x y, f (x + y) = f x + f y) := by
  let e := 𝒟.firstThickenIso h1 h2 h3 f21 f32 hf21 hf32 hses
  exact ⟨e.map_one, e.map_mul, e.map_zero, e.map_add⟩

/-- The first source ring maps to the trivial square-zero extension by the kernel
of its transported extension map. -/
def firstThickenToTrivial (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    σ1.source →+* TrivSqZeroExt 𝒟.carrier
      (kernelModule (DeformationSituation.toCarrierOver h1)) where
  toFun := (𝒟.firstThickenIso h1 h2 h3 f21 f32 hf21 hf32 hses).toFun
  map_one' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).1
  map_mul' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.1
  map_zero' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.2.1
  map_add' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.2.2

/-- The first-thickening ring map has the underlying function of the canonical
trivial square-zero isomorphism. -/
theorem firstThickenToTrivial_eq (𝒟 : DualObstruction X)
    {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses =
      { toFun := (𝒟.firstThickenIso h1 h2 h3 f21 f32 hf21 hf32 hses).toFun
        map_one' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).1
        map_mul' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.1
        map_zero' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.2.1
        map_add' := by exact (firstThickenToTrivial_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses).2.2.2 } :=
  rfl

/-- Fibre of the restricted lift over `Spec(A₁')`. -/
def restrictedFiber (𝒟 : DualObstruction X) {σ1 σ2 : DeformationSituation X}
    (f21 : DeformationSituation.Hom σ2 σ1) (ℓ : DeformationSituation.ObjectLift σ2) :
    X.p.Fiber (Over.mk σ1.sourceToS) :=
  Fiber.mk <|
    @IsHomLift.codomain_eq _ _ _ _ X.p _ _ σ1.obj
      (DeformationSituation.ObjectLift.restrict f21 ℓ).obj'
      (DeformationSituation.thickening σ1)
      (DeformationSituation.ObjectLift.restrict f21 ℓ).hom
      (DeformationSituation.ObjectLift.restrict f21 ℓ).isHomLift

/-- `restrictedFiber` is the fibre point of the restricted lift. -/
theorem restrictedFiber_eq (𝒟 : DualObstruction X) {σ1 σ2 : DeformationSituation X}
    (f21 : DeformationSituation.Hom σ2 σ1) (ℓ : DeformationSituation.ObjectLift σ2) :
    𝒟.restrictedFiber f21 ℓ =
      Fiber.mk
        (@IsHomLift.codomain_eq _ _ _ _ X.p _ _ σ1.obj
          (DeformationSituation.ObjectLift.restrict f21 ℓ).obj'
          (DeformationSituation.thickening σ1)
          (DeformationSituation.ObjectLift.restrict f21 ℓ).hom
          (DeformationSituation.ObjectLift.restrict f21 ℓ).isHomLift) :=
  rfl

/-- The geometric base-ring maps commute with source maps of deformation
situations. -/
private theorem sourceBaseHom_naturality (𝒟 : DualObstruction X)
    {σ τ : DeformationSituation X}
    (hσ : σ.IsOver 𝒟.toObjectOverSpec) (hτ : τ.IsOver 𝒟.toObjectOverSpec)
    (f : DeformationSituation.Hom σ τ) :
    f.toSourceHom.comp (𝒟.sourceBaseHom hσ) = 𝒟.sourceBaseHom hτ := by
  apply 𝒟.sourceBaseHom_unique hτ
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    𝒟.sourceBaseHom_comp_openImmersion hσ, f.sourceToS_comp]

private theorem firstThickenSpecHom_laws (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    Spec.map (CommRingCat.ofHom
      (𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses)) ≫ σ1.sourceToS =
      specTrivSqZero 𝒟.toS (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1))) :=
  by
    let f := DeformationSituation.sourceHomOver h2 h1 f21 hf21
    let g := DeformationSituation.sourceHomOver h3 h2 f32 hf32
    letI := hses
    let s := AlgebraicGeometry.Deformation.sectionHom f g
    have hs (r : 𝒟.base) : s (algebraMap 𝒟.base 𝒟.carrier r) =
        𝒟.sourceBaseHom h1 r := by
      have hπ := RingHom.congr_fun (𝒟.sourceBaseHom_comp_toCarrierOver h3) r
      have hn32 := RingHom.congr_fun (sourceBaseHom_naturality 𝒟 h3 h2 f32) r
      have hn21 := RingHom.congr_fun (sourceBaseHom_naturality 𝒟 h2 h1 f21) r
      have hfac : f.hom (g.hom (𝒟.sourceBaseHom h3 r)) =
          s (DeformationSituation.toCarrierOver h3 (𝒟.sourceBaseHom h3 r)) := by
        symm
        simp [s, AlgebraicGeometry.Deformation.sectionHom,
          RingHom.quotientKerEquivOfSurjective_symm_apply]
      change f21.toSourceHom (f32.toSourceHom (𝒟.sourceBaseHom h3 r)) =
        s (DeformationSituation.toCarrierOver h3 (𝒟.sourceBaseHom h3 r)) at hfac
      change DeformationSituation.toCarrierOver h3 (𝒟.sourceBaseHom h3 r) = _ at hπ
      change f32.toSourceHom (𝒟.sourceBaseHom h3 r) = _ at hn32
      change f21.toSourceHom (𝒟.sourceBaseHom h2 r) = _ at hn21
      rw [hπ, hn32, hn21] at hfac
      exact hfac.symm
    have he : (𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses).comp
        (𝒟.sourceBaseHom h1) =
        (TrivSqZeroExt.inlHom 𝒟.carrier
          (kernelModule (DeformationSituation.toCarrierOver h1))).comp
            (algebraMap 𝒟.base 𝒟.carrier) := by
      apply RingHom.ext
      intro r
      have hπ := RingHom.congr_fun (𝒟.sourceBaseHom_comp_toCarrierOver h1) r
      change DeformationSituation.toCarrierOver h1 (𝒟.sourceBaseHom h1 r) = _ at hπ
      change ((TrivSqZeroExt.inl _ + TrivSqZeroExt.inr ⟨_, _⟩) :
        TrivSqZeroExt 𝒟.carrier
          (kernelModule (DeformationSituation.toCarrierOver h1))) = TrivSqZeroExt.inl _
      ext <;> simp [hπ, hs, s, f, g]
    change Spec.map (CommRingCat.ofHom _) ≫ σ1.sourceToS =
      Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.inlHom 𝒟.carrier
          (kernelModule (DeformationSituation.toCarrierOver h1)))) ≫ 𝒟.toS
    let e := 𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses
    let i := TrivSqZeroExt.inlHom 𝒟.carrier
      (kernelModule (DeformationSituation.toCarrierOver h1))
    calc
      Spec.map (CommRingCat.ofHom e) ≫ σ1.sourceToS =
          Spec.map (CommRingCat.ofHom e) ≫
            (Spec.map (CommRingCat.ofHom (𝒟.sourceBaseHom h1)) ≫ 𝒟.openImmersion) :=
        congrArg (fun k ↦ Spec.map (CommRingCat.ofHom e) ≫ k)
          (𝒟.sourceBaseHom_comp_openImmersion h1).symm
      _ = Spec.map (CommRingCat.ofHom (e.comp (𝒟.sourceBaseHom h1))) ≫
          𝒟.openImmersion := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom (i.comp (algebraMap 𝒟.base 𝒟.carrier))) ≫
          𝒟.openImmersion := by rw [he]
      _ = Spec.map (CommRingCat.ofHom i) ≫ 𝒟.toS := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- The `Over S` morphism `Spec(A[I₁]) ⟶ Spec(A₁')` of `firstThickenToTrivial`. -/
def firstThickenSpecHom (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    Over.mk (specTrivSqZero 𝒟.toS
        (ModuleCat.of 𝒟.carrier
          (kernelModule (DeformationSituation.toCarrierOver h1)))) ⟶
      Over.mk σ1.sourceToS :=
  specOverHom
    (CommRingCat.ofHom (𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses))
    (by exact firstThickenSpecHom_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses)

/-- `firstThickenSpecHom` is `specOverHom` of `firstThickenToTrivial`. -/
theorem firstThickenSpecHom_eq (𝒟 : DualObstruction X)
    {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32)) :
    𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses =
      specOverHom
        (CommRingCat.ofHom (𝒟.firstThickenToTrivial h1 h2 h3 f21 f32 hf21 hf32 hses))
        (by exact firstThickenSpecHom_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses) :=
  rfl

private theorem liftToTrivialHom_laws (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    X.p.IsHomLift
      ((specOverHom
      (trivSqZeroHom (CommRingCat.of 𝒟.carrier) (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1))))
      (trivSqZeroHom_comp 𝒟.toS (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1))))) ≫ 𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses)
      (eqToHom (congrArg ObjectOverSpec.obj h1).symm ≫
        (DeformationSituation.ObjectLift.restrict f21 ℓ).hom) :=
  by
    rcases σ1 with ⟨ξ1, source1, extension1, toS1, comp1⟩
    dsimp only [DeformationSituation.IsOver] at h1
    cases h1
    apply (IsHomLift.comp_eqToHom_lift_iff X.p _ _ _).2
    convert (DeformationSituation.ObjectLift.restrict f21 ℓ).isHomLift using 1
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) =
      Spec.map (CommRingCat.ofHom extension1.hom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    apply CommRingCat.Hom.ext
    apply RingHom.ext
    intro a
    change extension1.hom a + 0 = extension1.hom a
    exact add_zero _

/-- The total morphism of the restricted lift after `A₁' ≃ A[I₁]`. -/
def liftToTrivialHom (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    𝒟.obj ⟶
      (Chosen.reindexObj X.p
        (𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses)
        (𝒟.restrictedFiber f21 ℓ)).1 :=
  FiberedCategoryOver.Groupoids.cartesianFactorOf X.p
    (𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses)
    (specOverHom
      (trivSqZeroHom (CommRingCat.of 𝒟.carrier)
              (ModuleCat.of 𝒟.carrier
                (kernelModule (DeformationSituation.toCarrierOver h1))))
      (trivSqZeroHom_comp 𝒟.toS
              (ModuleCat.of 𝒟.carrier
                (kernelModule (DeformationSituation.toCarrierOver h1)))))
    (𝒟.restrictedFiber f21 ℓ)
    (eqToHom (congrArg ObjectOverSpec.obj h1).symm ≫
      (DeformationSituation.ObjectLift.restrict f21 ℓ).hom)
    (by exact liftToTrivialHom_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses ℓ)

/-- `liftToTrivialHom` is the cartesian factor of the restricted lift. -/
theorem liftToTrivialHom_eq (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    𝒟.liftToTrivialHom h1 h2 h3 f21 f32 hf21 hf32 hses ℓ =
      FiberedCategoryOver.Groupoids.cartesianFactorOf X.p
        (𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses)
        (specOverHom
          (trivSqZeroHom (CommRingCat.of 𝒟.carrier)
              (ModuleCat.of 𝒟.carrier
                (kernelModule (DeformationSituation.toCarrierOver h1))))
          (trivSqZeroHom_comp 𝒟.toS
              (ModuleCat.of 𝒟.carrier
                (kernelModule (DeformationSituation.toCarrierOver h1)))))
        (𝒟.restrictedFiber f21 ℓ)
        (eqToHom (congrArg ObjectOverSpec.obj h1).symm ≫
          (DeformationSituation.ObjectLift.restrict f21 ℓ).hom)
        (by exact liftToTrivialHom_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses ℓ) :=
  rfl

private theorem liftClass_laws (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    X.p.IsHomLift (specOverHom
      (trivSqZeroHom (CommRingCat.of 𝒟.carrier) (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1))))
      (trivSqZeroHom_comp 𝒟.toS (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1)))))
      (𝒟.liftToTrivialHom h1 h2 h3 f21 f32 hf21 hf32 hses ℓ) :=
  by
    simpa [liftToTrivialHom] using
      (FiberedCategoryOver.Groupoids.cartesianFactorOf_isHomLift
        X.p
        (𝒟.firstThickenSpecHom h1 h2 h3 f21 f32 hf21 hf32 hses)
        (specOverHom
          (trivSqZeroHom (CommRingCat.of 𝒟.carrier)
            (ModuleCat.of 𝒟.carrier
              (kernelModule (DeformationSituation.toCarrierOver h1))))
          (trivSqZeroHom_comp 𝒟.toS
            (ModuleCat.of 𝒟.carrier
              (kernelModule (DeformationSituation.toCarrierOver h1)))))
        (𝒟.restrictedFiber f21 ℓ)
        (eqToHom (congrArg ObjectOverSpec.obj h1).symm ≫
          (DeformationSituation.ObjectLift.restrict f21 ℓ).hom)
        (liftToTrivialHom_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses ℓ))

/-- The `H¹`-class attached to a lift of the first thickening after identifying
`A₁' ≃ A[I₁]`. -/
def liftClass (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    (homologyTensor 𝒟.complex 1).obj (DeformationSituation.kernelOver h1) :=
  (homologyTensor 𝒟.complex 1).map (𝒟.kernelOverHom h1) (
      ULift.down
    (𝒟.tangentIso.hom.app (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1)))
      ((tangentForget (Spectrum.ObjectOverSpec.toFiber 𝒟.toObjectOverSpec)
          (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1)))).symm
        (lifts.mk
          (@UnderLift.ofHom _ _ _ _ X.p _ _ _
            (Spectrum.ObjectOverSpec.toFiber 𝒟.toObjectOverSpec) _
            (𝒟.liftToTrivialHom h1 h2 h3 f21 f32 hf21 hf32 hses ℓ)
            (by exact liftClass_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses ℓ))))))

/-- `liftClass` is the `H¹` image of the restricted lift after `A₁' ≃ A[I₁]`
and `T_x ≅ H¹(K ⊗^L -)`. -/
theorem liftClass_eq (𝒟 : DualObstruction X) {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (ℓ : DeformationSituation.ObjectLift σ2) :
    𝒟.liftClass h1 h2 h3 f21 f32 hf21 hf32 hses ℓ =
      (homologyTensor 𝒟.complex 1).map (𝒟.kernelOverHom h1) (
      ULift.down
        (𝒟.tangentIso.hom.app (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1)))
          ((tangentForget (Spectrum.ObjectOverSpec.toFiber 𝒟.toObjectOverSpec)
              (ModuleCat.of 𝒟.carrier (kernelModule (DeformationSituation.toCarrierOver h1)))).symm
            (lifts.mk
              (@UnderLift.ofHom _ _ _ _ X.p _ _ _
                (Spectrum.ObjectOverSpec.toFiber 𝒟.toObjectOverSpec) _
                (𝒟.liftToTrivialHom h1 h2 h3 f21 f32 hf21 hf32 hses ℓ)
                (by exact liftClass_laws 𝒟 h1 h2 h3 f21 f32 hf21 hf32 hses ℓ)))))) :=
  rfl

/-- Compatibility of obstruction classes with the connecting map of a short
exact sequence of deformation situations. -/
def IsConnectingCompatible (𝒟 : DualObstruction X) : Prop :=
  ∀ {σ1 σ2 σ3 : DeformationSituation X}
    (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
    (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
    (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
    (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
    (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
    (hrest21 : f21.restriction = DeformationSituation.objHomIdOver h2 h1)
    (hrest32 : f32.restriction = DeformationSituation.objHomIdOver h3 h2)
    (hses : AlgebraicGeometry.Deformation.IsShortExact
      (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
      (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
    (hker : (𝒟.kernelShortComplex h1 h2 h3 f21 f32 hf21 hf32 hses).ShortExact)
    (ℓ : DeformationSituation.ObjectLift σ2),
    𝒟.obstruction h3 =
      𝒟.connecting hker (𝒟.liftClass h1 h2 h3 f21 f32 hf21 hf32 hses ℓ)

/-- Connecting compatibility is the identity `o_x(A₃') = ∂θ` for the `H¹`-class
`θ` of the restricted middle lift, after `A₁' ≃ A[I₁]` and `T_x ≅ H¹`. -/
theorem IsConnectingCompatible_iff (𝒟 : DualObstruction X) :
    IsConnectingCompatible 𝒟 ↔
      ∀ {σ1 σ2 σ3 : DeformationSituation X}
        (h1 : σ1.IsOver 𝒟.toObjectOverSpec) (h2 : σ2.IsOver 𝒟.toObjectOverSpec)
        (h3 : σ3.IsOver 𝒟.toObjectOverSpec)
        (f21 : DeformationSituation.Hom σ2 σ1) (f32 : DeformationSituation.Hom σ3 σ2)
        (hf21 : f21.toRingHom = DeformationSituation.ringHomIdOver h2 h1)
        (hf32 : f32.toRingHom = DeformationSituation.ringHomIdOver h3 h2)
        (hrest21 : f21.restriction = DeformationSituation.objHomIdOver h2 h1)
        (hrest32 : f32.restriction = DeformationSituation.objHomIdOver h3 h2)
        (hses : AlgebraicGeometry.Deformation.IsShortExact
          (DeformationSituation.sourceHomOver h2 h1 f21 hf21)
          (DeformationSituation.sourceHomOver h3 h2 f32 hf32))
        (hker : (𝒟.kernelShortComplex h1 h2 h3 f21 f32 hf21 hf32 hses).ShortExact)
        (ℓ : DeformationSituation.ObjectLift σ2),
        𝒟.obstruction h3 =
          𝒟.connecting hker (𝒟.liftClass h1 h2 h3 f21 f32 hf21 hf32 hses ℓ) :=
  Iff.rfl

/-- A class in `H¹(K ⊗^L NL{A⁄Λ})` recovers every obstruction `o_x(A')` along
the canonical geometric tower `Λ → A' → A` of a deformation situation over `𝒟`. -/
def RecoversObstructions (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier)) : Prop :=
  ∀ (σ : DeformationSituation X) (hσ : σ.IsOver 𝒟.toObjectOverSpec),
    𝒟.evalExtension ξ hσ = 𝒟.obstruction hσ

/-- `RecoversObstructions` is the identity `ξ_{A'} = o_x(A')` for every
deformation situation over `𝒟`, using the constructed `sourceAlgHom`. -/
theorem recoversObstructions_iff (𝒟 : DualObstruction X)
    (ξ : homologyTensorDerived 𝒟.complex 1
      (Algebra.naiveCotangentObject 𝒟.base 𝒟.carrier)) :
    RecoversObstructions 𝒟 ξ ↔
      ∀ (σ : DeformationSituation X) (hσ : σ.IsOver 𝒟.toObjectOverSpec),
        𝒟.evalExtension ξ hσ = 𝒟.obstruction hσ :=
  Iff.rfl

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
