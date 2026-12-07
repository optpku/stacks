module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Logic.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient.Presentation

/-!
# Affine line and Spec(K) modulo a ℤ-action

This module records the common base `Spec(ULift ℤ)`, the objects `Spec(K)` and `𝔸¹_K` over that
base, the action of an automorphism `σ` together with integer translation, and the two étale
equivalence relations presenting `Spec(K)/ℤ` and `𝔸¹_K/ℤ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AffineSpace
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre

/-- The common base scheme `S = Spec(ULift ℤ)`. -/
abbrev base : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ))

/-- The spectrum of a characteristic-zero field `K`. -/
abbrev specK (K : Type u) [Field K] [CharZero K] : Scheme.{u} :=
  Spec (CommRingCat.of K)

/-- The affine line `𝔸¹_K`. -/
abbrev affineLine (K : Type u) [Field K] [CharZero K] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); specK K)

/-- The structure morphism `Spec(K) ⟶ Spec(ULift ℤ)` induced by `ULift ℤ → K`. -/
def specToBase (K : Type u) [Field K] [CharZero K] : specK K ⟶ base.{u} :=
  Spec.map (CommRingCat.ofHom ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom))

/-- The scheme `Spec(K)` as an object over `Spec(ULift ℤ)`. -/
def specOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  Over.mk (specToBase K)

/-- The underlying scheme of `specOver K` is `Spec(K)`. -/
theorem specOver_left (K : Type u) [Field K] [CharZero K] :
    (specOver K).left = specK K := rfl

/-- The structure morphism of `specOver K` is `specToBase K`. -/
theorem specOver_hom (K : Type u) [Field K] [CharZero K] :
    (specOver K).hom = specToBase K := rfl

/-- The scheme `𝔸¹_K` as an object over `Spec(ULift ℤ)`. -/
def affineOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  Over.mk (affineLine K ↘ specK K ≫ specToBase K)

/-- The underlying scheme of `affineOver K` is the affine line over `K`. -/
theorem affineOver_left (K : Type u) [Field K] [CharZero K] :
    (affineOver K).left = affineLine K := rfl

/-- The structure morphism of `affineOver K` is the composite through `Spec(K)`. -/
theorem affineOver_hom (K : Type u) [Field K] [CharZero K] :
    (affineOver K).hom = affineLine K ↘ specK K ≫ specToBase K := rfl

/-- The affine-line projection `𝔸¹_K ⟶ Spec(K)` is compatible with the two structure morphisms
over `Spec(ULift ℤ)`. -/
theorem structureHom_w (K : Type u) [Field K] [CharZero K] :
    (affineLine K ↘ specK K) ≫ (specOver K).hom = (affineOver K).hom := rfl

/-- The structure morphism `𝔸¹_K ⟶ Spec(K)` as a morphism over `Spec(ULift ℤ)`. -/
def structureHom (K : Type u) [Field K] [CharZero K] :
    affineOver K ⟶ specOver K :=
  Over.homMk (affineLine K ↘ specK K) (structureHom_w K)

/-- The underlying scheme morphism of `structureHom K` is the affine-line projection. -/
theorem structureHom_left (K : Type u) [Field K] [CharZero K] :
    (structureHom K).left = affineLine K ↘ specK K := rfl

/-- The underlying scheme morphism of the `n`-th power of `σ`. -/
def specActLeft (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specK K ⟶ specK K :=
  Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom)

/-- Powers of `σ` are morphisms over `Spec(ULift ℤ)`. -/
theorem specAct_w (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specActLeft K σ n ≫ specToBase K = specToBase K := by
  unfold specActLeft specToBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext x
  simp

/-- The automorphism `σ ^ n` as an endomorphism of `Spec(K)` over `Spec(ULift ℤ)`. -/
def specAct (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specOver K ⟶ specOver K :=
  Over.homMk (specActLeft K σ n) (specAct_w K σ n)

/-- The underlying scheme morphism of `specAct K σ n` is `specActLeft K σ n`. -/
theorem specAct_left (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    (specAct K σ n).left = specActLeft K σ n := rfl

/-- The zero power of `σ` acts as the identity on `Spec(K)`. -/
theorem specAct_zero (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    specAct K σ 0 = 𝟙 (specOver K) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ ^ (0 : ℤ)).toRingHom) = 𝟙 _
  simp
  rfl

/-- The action of powers of `σ` is a homomorphism from `(ℤ, +)`. -/
theorem specAct_add (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (m n : ℤ) :
    specAct K σ (m + n) = specAct K σ m ≫ specAct K σ n := by
  apply Over.OverMorphism.ext
  change specActLeft K σ (m + n) = specActLeft K σ m ≫ specActLeft K σ n
  unfold specActLeft
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, zpow_add]
  rfl

/-- The action of `σ ^ n` is inverted by `σ ^ (-n)`. -/
theorem specAct_neg (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specAct K σ n ≫ specAct K σ (-n) = 𝟙 (specOver K) := by
  rw [← specAct_add, add_neg_cancel, specAct_zero]

/-- The combined action on `𝔸¹_K`: apply `σ ^ n` to coefficients, then translate `t ↦ t + n`. -/
def affineActLeft (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineLine K ⟶ affineLine K :=
  AffineSpace.map (ULift.{u} (Fin 1)) (specActLeft K σ n) ≫ AffineLineQuotient.translateLeft K n

/-- The combined action is a morphism of `𝔸¹_K` over `Spec(ULift ℤ)`. -/
theorem affineAct_w (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineActLeft K σ n ≫ (affineOver K).hom = (affineOver K).hom := by
  change (AffineSpace.map _ (specActLeft K σ n) ≫
    AffineLineQuotient.translateLeft K n) ≫
      (affineLine K ↘ specK K ≫ specToBase K) = _
  rw [← Category.assoc, Category.assoc (AffineSpace.map _ _) _ _,
    AffineLineQuotient.translate_w, AffineSpace.map_over, Category.assoc, specAct_w]
  rfl

/-- The combined `σ`-and-translation action as an endomorphism of `𝔸¹_K` over `Spec(ULift ℤ)`. -/
def affineAct (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineOver K ⟶ affineOver K :=
  Over.homMk (affineActLeft K σ n) (affineAct_w K σ n)

/-- The underlying scheme morphism of `affineAct K σ n` is `affineActLeft K σ n`. -/
theorem affineAct_left (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    (affineAct K σ n).left = affineActLeft K σ n := rfl

/-- The zero action on the affine line is the identity. -/
theorem affineAct_zero (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    affineAct K σ 0 = 𝟙 (affineOver K) := by
  apply Over.OverMorphism.ext
  have hs := congrArg (fun f ↦ f.left) (specAct_zero K σ)
  have ht := congrArg (fun f ↦ f.left) (AffineLineQuotient.translate_zero K)
  change specActLeft K σ 0 = 𝟙 _ at hs
  change AffineLineQuotient.translateLeft K 0 = 𝟙 _ at ht
  change AffineSpace.map _ (specActLeft K σ 0) ≫
    AffineLineQuotient.translateLeft K 0 = 𝟙 _
  rw [hs, ht, AffineSpace.map_id, Category.id_comp]

/-- The combined action is a homomorphism from `(ℤ, +)`. -/
theorem affineAct_add (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (m n : ℤ) :
    affineAct K σ (m + n) = affineAct K σ m ≫ affineAct K σ n := by
  apply Over.OverMorphism.ext
  have hs := congrArg (fun f ↦ f.left) (specAct_add K σ m n)
  change specActLeft K σ (m + n) = specActLeft K σ m ≫ specActLeft K σ n at hs
  change affineActLeft K σ (m + n) = affineActLeft K σ m ≫ affineActLeft K σ n
  apply AffineSpace.hom_ext
  · have ht : AffineLineQuotient.translateLeft K m ≫
        (affineLine K ↘ specK K) ≫ specActLeft K σ n =
        (affineLine K ↘ specK K) ≫ specActLeft K σ n := by
      rw [← Category.assoc, AffineLineQuotient.translate_w]
    simp only [affineActLeft, Category.assoc, AffineLineQuotient.translate_w,
      AffineSpace.map_over, AffineSpace.map_over_assoc, hs, ht]
  · intro i
    simp [affineActLeft,
      AffineLineQuotient.translateLeft, map_add, map_intCast, add_assoc]

/-- The combined action by `-n` is inverse to the action by `n`. -/
theorem affineAct_neg (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineAct K σ n ≫ affineAct K σ (-n) = 𝟙 (affineOver K) := by
  rw [← affineAct_add, add_neg_cancel, affineAct_zero]

/-- The structure morphism `𝔸¹_K ⟶ Spec(K)` is equivariant for the two `ℤ`-actions. -/
theorem structureHom_equivariant (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineAct K σ n ≫ structureHom K = structureHom K ≫ specAct K σ n := by
  apply Over.OverMorphism.ext
  change affineActLeft K σ n ≫ affineLine K ↘ specK K =
    (affineLine K ↘ specK K) ≫ specActLeft K σ n
  simp [affineActLeft]

/-- The `n`-th summand of the relation on `Spec(K)` is a copy of `Spec(K)`. -/
def specRelationComponent (K : Type u) [Field K] [CharZero K] : ℤ → Over (base.{u}) :=
  fun _ ↦ specOver K

/-- The component of the spec relation on the summand indexed by `n` is `(σ ^ n, id)`. -/
def specRelationComponentHom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    specRelationComponent K n ⟶ specOver K ⨯ specOver K :=
  prod.lift (specAct K σ n) (𝟙 (specOver K))

/-- The relation scheme `∐_{n : ℤ} Spec(K)` as an object over `Spec(ULift ℤ)`. -/
def specRelationOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  ∐ specRelationComponent K

/-- The morphism `j : ∐_n Spec(K) ⟶ Spec(K) ×_S Spec(K)` sending `(n, z)` to `(σ ^ n (z), z)`. -/
def specRelationHom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    specRelationOver K ⟶ specOver K ⨯ specOver K :=
  Sigma.desc (specRelationComponentHom K σ)

/-- The pre-relation on `Spec(K)` over `S` with source `∐_n Spec(K)` and defining map `j`. -/
def specRelation (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    PreRelation (specOver K) :=
  PreRelation.ofHom (specRelationHom K σ)

/-- The first projection of the spec relation, restricted to the `n`-th summand, is `σ ^ n`. -/
theorem specRelation_t_ι (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    Sigma.ι (specRelationComponent K) n ≫ (specRelation K σ).t = specAct K σ n := by
  change Sigma.ι (specRelationComponent K) n ≫
    Sigma.desc (specRelationComponentHom K σ) ≫ prod.fst = _
  rw [Sigma.ι_desc_assoc]
  simp [specRelationComponentHom, prod.lift_fst]

/-- The second projection of the spec relation, restricted to the `n`-th summand, is the
identity. -/
theorem specRelation_s_ι (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    Sigma.ι (specRelationComponent K) n ≫ (specRelation K σ).s = 𝟙 (specOver K) := by
  change Sigma.ι (specRelationComponent K) n ≫
    Sigma.desc (specRelationComponentHom K σ) ≫ prod.snd = _
  rw [Sigma.ι_desc_assoc]
  simp [specRelationComponentHom, prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Transport the property along an isomorphism of relation objects. -/
private theorem isEtaleEquivalenceRelation_of_iso {S : Scheme.{u}} {U : Over S} (P Q : PreRelation U)
    (e : P.left ≅ Q.left) (ht : e.hom ≫ Q.t = P.t) (hs : e.hom ≫ Q.s = P.s)
    [Q.IsEtaleEquivalenceRelation] : P.IsEtaleEquivalenceRelation := by
  have ht' : e.inv ≫ P.t = Q.t := by rw [← ht]; simp
  have hs' : e.inv ≫ P.s = Q.s := by rw [← hs]; simp
  have hQ := PreRelation.IsEtaleEquivalenceRelation.isEquivalenceRelation (P := Q)
  obtain ⟨q⟩ := hQ.nonempty_equivalenceRelation
  refine ⟨⟨⟨{
    right_cancellation := ?_
    r := q.r ≫ e.inv
    reflexivity₁ := ?_
    reflexivity₂ := ?_
    s := e.hom ≫ q.s ≫ e.inv
    symmetry₁ := ?_
    symmetry₂ := ?_
    c := pullback.cone P.s P.t
    isLimit := pullback.isLimit P.s P.t
    t := PullbackCone.IsLimit.lift q.isLimit
      (pullback.fst P.s P.t ≫ e.hom)
      (pullback.snd P.s P.t ≫ e.hom)
      (by simp only [Category.assoc, ht, hs]; exact pullback.condition) ≫ q.t ≫ e.inv
    transitivity₁ := ?_
    transitivity₂ := ?_
  }⟩⟩, ?_, ?_⟩
  · intro Y f g h₁ h₂
    apply (cancel_mono e.hom).mp
    exact q.right_cancellation (f ≫ e.hom) (g ≫ e.hom)
      (by simpa only [Category.assoc, ht] using h₁)
      (by simpa only [Category.assoc, hs] using h₂)
  · simp [ht']
  · simp [hs']
  · simpa only [Category.assoc, ht', q.symmetry₁] using hs
  · simpa only [Category.assoc, hs', q.symmetry₂] using ht
  · simp only [Category.assoc, ht', q.transitivity₁,
      PullbackCone.IsLimit.lift_fst_assoc, ht]
    rfl
  · simp only [Category.assoc, hs', q.transitivity₂,
      PullbackCone.IsLimit.lift_snd_assoc, hs]
    rfl
  · rw [← ht]
    change Etale (e.hom.left ≫ Q.t.left)
    haveI := PreRelation.IsEtaleEquivalenceRelation.etale_t (P := Q)
    infer_instance
  · rw [← hs]
    change Etale (e.hom.left ≫ Q.s.left)
    haveI := PreRelation.IsEtaleEquivalenceRelation.etale_s (P := Q)
    infer_instance

/-- An automorphism trivial on the residue field of a fixed point fixes evaluation there. -/
private theorem evaluation_eq_of_residueFieldMap_eq_id {X : Scheme.{u}} (f : X ⟶ X)
    {x : X} (hx : f x = x)
    (h : (X.residueFieldCongr hx.symm).hom ≫ f.residueFieldMap x = 𝟙 _) :
    X.Γevaluation x = f.appTop ≫ X.Γevaluation x := by
  have he : X.Γevaluation x ≫ (X.residueFieldCongr hx.symm).hom =
      X.Γevaluation (f x) := by
    have heval : ∀ {a b : X} (e : a = b),
        X.Γevaluation a ≫ (X.residueFieldCongr e).hom = X.Γevaluation b := by
      intro a b e
      subst b
      simp
    exact heval hx.symm
  have hnat := Scheme.Γevaluation_naturality f x
  rwa [← he, Category.assoc, h, Category.comp_id] at hnat

set_option backward.isDefEq.respectTransparency false in
/-- An infinite-order coefficient automorphism acts freely on the residue field of its spectrum. -/
theorem eq_zero_of_specAct_residueFieldMap_eq_id
    (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (hσ : ¬ IsOfFinOrder σ) (n : ℤ)
    {x : specK K} (hx : specActLeft K σ n x = x)
    (h : ((specK K).residueFieldCongr hx.symm).hom ≫
      (specActLeft K σ n).residueFieldMap x = 𝟙 _) : n = 0 := by
  have he := evaluation_eq_of_residueFieldMap_eq_id (specActLeft K σ n) hx h
  let e : CommRingCat.of K ⟶ (specK K).residueField x :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (specK K).Γevaluation x
  have he' : e = CommRingCat.ofHom (σ ^ n).toRingHom ≫ e := by
    calc
      e = (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          (specActLeft K σ n).appTop ≫ (specK K).Γevaluation x :=
        congrArg (fun f ↦ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f) he
      _ = CommRingCat.ofHom (σ ^ n).toRingHom ≫ e := by
        dsimp only [e, specActLeft]
        rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  have hp : σ ^ n = 1 := by
    ext a
    exact e.hom.injective (ConcreteCategory.congr_hom he' a).symm
  apply (injective_zpow_iff_not_isOfFinOrder.mpr hσ)
  simpa using hp

set_option backward.isDefEq.respectTransparency false in
/-- The `ℤ`-action by powers of an infinite-order automorphism `σ` is an étale
equivalence relation on `Spec(K)`. -/
instance instIsEtaleEquivalenceRelation_specRelation
    (K : Type u) [Field K] [CharZero K] (σ : RingAut K) [hσ : Fact (¬ IsOfFinOrder σ)] :
    (specRelation K σ).IsEtaleEquivalenceRelation := by
  let ρ : Multiplicative (ULift.{u} ℤ) →* Aut (specOver K) :=
    { toFun n :=
        { hom := specAct K σ n.toAdd.down
          inv := specAct K σ (-n.toAdd.down)
          hom_inv_id := specAct_neg K σ n.toAdd.down
          inv_hom_id := by simpa using specAct_neg K σ (-n.toAdd.down) }
      map_one' := by
        apply CategoryTheory.Aut.ext
        exact specAct_zero K σ
      map_mul' := by
        intro m n
        apply CategoryTheory.Aut.ext
        change specAct K σ (m.toAdd.down + n.toAdd.down) = _
        rw [CategoryTheory.Aut.Aut_mul_def]
        change specAct K σ (m.toAdd.down + n.toAdd.down) =
          specAct K σ n.toAdd.down ≫ specAct K σ m.toAdd.down
        rw [← specAct_add]
        simp [add_comm] }
  haveI : PreRelation.IsResidueFieldFree ρ := ⟨by
    intro x n hn hx h
    have hzero : n.toAdd.down = 0 :=
      eq_zero_of_specAct_residueFieldMap_eq_id K σ hσ.out n.toAdd.down hx h
    apply hn
    change n = Multiplicative.ofAdd (ULift.up 0)
    exact congrArg (fun z : ℤ ↦ Multiplicative.ofAdd (ULift.up z)) hzero⟩
  let Q := PreRelation.ofAut ρ
  haveI : Q.IsEtaleEquivalenceRelation :=
    PreRelation.instIsEtaleEquivalenceRelation_ofAut ρ
  let indexEquiv : Multiplicative (ULift.{u} ℤ) ≃ ℤ :=
    { toFun n := n.toAdd.down
      invFun n := Multiplicative.ofAdd (ULift.up n)
      left_inv _ := rfl
      right_inv _ := rfl }
  let e : Q.left ≅ (specRelation K σ).left :=
    Sigma.reindex indexEquiv (specRelationComponent K)
  have ht : e.hom ≫ (specRelation K σ).t = Q.t := by
    apply Sigma.hom_ext (f := specRelationComponent K ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (specRelationComponent K) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (specRelationComponent K) n
    calc
      Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ (e.hom ≫ (specRelation K σ).t) =
          (Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ e.hom) ≫ (specRelation K σ).t :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (specRelationComponent K) (indexEquiv n) ≫ (specRelation K σ).t :=
        congrArg (fun f ↦ f ≫ (specRelation K σ).t) hi
      _ = specAct K σ n.toAdd.down := specRelation_t_ι K σ (indexEquiv n)
      _ = Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ Q.t := by
        change specAct K σ n.toAdd.down =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ specOver K) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (specOver K))) ≫ prod.fst
        simp [ρ]
  have hs : e.hom ≫ (specRelation K σ).s = Q.s := by
    apply Sigma.hom_ext (f := specRelationComponent K ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (specRelationComponent K) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (specRelationComponent K) n
    calc
      Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ (e.hom ≫ (specRelation K σ).s) =
          (Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ e.hom) ≫ (specRelation K σ).s :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (specRelationComponent K) (indexEquiv n) ≫ (specRelation K σ).s :=
        congrArg (fun f ↦ f ≫ (specRelation K σ).s) hi
      _ = 𝟙 (specOver K) := specRelation_s_ι K σ (indexEquiv n)
      _ = Sigma.ι (specRelationComponent K ∘ indexEquiv) n ≫ Q.s := by
        change 𝟙 (specOver K) =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ specOver K) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (specOver K))) ≫ prod.snd
        simp
  exact isEtaleEquivalenceRelation_of_iso (specRelation K σ) Q e.symm
    (by rw [← ht]; simp) (by rw [← hs]; simp)

/-- The `n`-th summand of the relation on `𝔸¹_K` is a copy of `𝔸¹_K`. -/
def affineRelationComponent (K : Type u) [Field K] [CharZero K] : ℤ → Over (base.{u}) :=
  fun _ ↦ affineOver K

/-- The component of the affine relation on the summand indexed by `n` is `(affineAct n, id)`. -/
def affineRelationComponentHom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    affineRelationComponent K n ⟶ affineOver K ⨯ affineOver K :=
  prod.lift (affineAct K σ n) (𝟙 (affineOver K))

/-- The relation scheme `∐_{n : ℤ} 𝔸¹_K` as an object over `Spec(ULift ℤ)`. -/
def affineRelationOver (K : Type u) [Field K] [CharZero K] : Over (base.{u}) :=
  ∐ affineRelationComponent K

/-- The morphism `j : ∐_n 𝔸¹_K ⟶ 𝔸¹_K ×_S 𝔸¹_K` sending `(n, w)` to `(n · w, w)`. -/
def affineRelationHom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    affineRelationOver K ⟶ affineOver K ⨯ affineOver K :=
  Sigma.desc (affineRelationComponentHom K σ)

/-- The pre-relation on `𝔸¹_K` over `S` with source `∐_n 𝔸¹_K` and defining map `j`. -/
def affineRelation (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    PreRelation (affineOver K) :=
  PreRelation.ofHom (affineRelationHom K σ)

/-- The first projection of the affine relation, restricted to the `n`-th summand, is the
combined action. -/
theorem affineRelation_t_ι (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    Sigma.ι (affineRelationComponent K) n ≫ (affineRelation K σ).t = affineAct K σ n := by
  change Sigma.ι (affineRelationComponent K) n ≫
    Sigma.desc (affineRelationComponentHom K σ) ≫ prod.fst = _
  rw [Sigma.ι_desc_assoc]
  simp [affineRelationComponentHom, prod.lift_fst]

/-- The second projection of the affine relation, restricted to the `n`-th summand, is the
identity. -/
theorem affineRelation_s_ι (K : Type u) [Field K] [CharZero K] (σ : RingAut K) (n : ℤ) :
    Sigma.ι (affineRelationComponent K) n ≫ (affineRelation K σ).s = 𝟙 (affineOver K) := by
  change Sigma.ι (affineRelationComponent K) n ≫
    Sigma.desc (affineRelationComponentHom K σ) ≫ prod.snd = _
  rw [Sigma.ι_desc_assoc]
  simp [affineRelationComponentHom, prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- A combined coefficient-and-translation action inducing the identity on the residue field of a fixed point is trivial.
This verifies the freeness condition in Stacks, Tag 02Z2, directly on the affine coordinate. -/
theorem eq_zero_of_affineAct_residueFieldMap_eq_id (K : Type u) [Field K] [CharZero K]
    (σ : RingAut K) (n : ℤ)
    {x : (affineOver K).left} (hx : affineActLeft K σ n x = x)
    (h : ((affineOver K).left.residueFieldCongr hx.symm).hom ≫
      (affineActLeft K σ n).residueFieldMap x = 𝟙 _) : n = 0 := by
  let X := (affineOver K).left
  have hc : CharZero (X.residueField x) := by
    let f : CommRingCat.of K ⟶ X.residueField x :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (affineLine K ↘ specK K).appTop ≫ X.Γevaluation x
    exact (RingHom.charZero_iff f.hom.injective).mp inferInstance
  letI := hc
  have hnat := evaluation_eq_of_residueFieldMap_eq_id (affineActLeft K σ n) hx h
  have hv := ConcreteCategory.congr_hom hnat (coord (specK K) (ULift.up 0))
  change X.Γevaluation x (coord (specK K) (ULift.up 0)) =
    X.Γevaluation x ((affineActLeft K σ n).appTop (coord (specK K) (ULift.up 0))) at hv
  simp only [affineActLeft, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineLineQuotient.translateLeft, homOfVector_appTop_coord, map_add, map_intCast,
    AffineSpace.map_appTop_coord] at hv
  have hn : (n : X.residueField x) = 0 := add_left_cancel (hv.symm.trans (add_zero _).symm)
  exact Int.cast_eq_zero.mp hn

set_option backward.isDefEq.respectTransparency false in
/-- Integer translation together with the coefficient action of `σ` is an étale equivalence
relation on `𝔸¹_K`. -/
instance instIsEtaleEquivalenceRelation_affineRelation
    (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    (affineRelation K σ).IsEtaleEquivalenceRelation := by
  let ρ : Multiplicative (ULift.{u} ℤ) →* Aut (affineOver K) :=
    { toFun n :=
        { hom := affineAct K σ n.toAdd.down
          inv := affineAct K σ (-n.toAdd.down)
          hom_inv_id := affineAct_neg K σ n.toAdd.down
          inv_hom_id := by simpa using affineAct_neg K σ (-n.toAdd.down) }
      map_one' := by
        apply CategoryTheory.Aut.ext
        exact affineAct_zero K σ
      map_mul' := by
        intro m n
        apply CategoryTheory.Aut.ext
        change affineAct K σ (m.toAdd.down + n.toAdd.down) = _
        rw [CategoryTheory.Aut.Aut_mul_def]
        change affineAct K σ (m.toAdd.down + n.toAdd.down) =
          affineAct K σ n.toAdd.down ≫ affineAct K σ m.toAdd.down
        rw [← affineAct_add]
        simp [add_comm] }
  haveI : PreRelation.IsResidueFieldFree ρ := ⟨by
    intro x n hn hx h
    have hzero : n.toAdd.down = 0 :=
      eq_zero_of_affineAct_residueFieldMap_eq_id K σ n.toAdd.down hx h
    apply hn
    change n = Multiplicative.ofAdd (ULift.up 0)
    exact congrArg (fun z : ℤ ↦ Multiplicative.ofAdd (ULift.up z)) hzero⟩
  let Q := PreRelation.ofAut ρ
  haveI : Q.IsEtaleEquivalenceRelation :=
    PreRelation.instIsEtaleEquivalenceRelation_ofAut ρ
  let indexEquiv : Multiplicative (ULift.{u} ℤ) ≃ ℤ :=
    { toFun n := n.toAdd.down
      invFun n := Multiplicative.ofAdd (ULift.up n)
      left_inv _ := rfl
      right_inv _ := rfl }
  let e : Q.left ≅ (affineRelation K σ).left :=
    Sigma.reindex indexEquiv (affineRelationComponent K)
  have ht : e.hom ≫ (affineRelation K σ).t = Q.t := by
    apply Sigma.hom_ext (f := affineRelationComponent K ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (affineRelationComponent K) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (affineRelationComponent K) n
    calc
      Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ (e.hom ≫ (affineRelation K σ).t) =
          (Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ e.hom) ≫ (affineRelation K σ).t :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (affineRelationComponent K) (indexEquiv n) ≫ (affineRelation K σ).t :=
        congrArg (fun f ↦ f ≫ (affineRelation K σ).t) hi
      _ = affineAct K σ n.toAdd.down := affineRelation_t_ι K σ (indexEquiv n)
      _ = Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ Q.t := by
        change affineAct K σ n.toAdd.down =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ affineOver K) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (affineOver K))) ≫ prod.fst
        simp [ρ]
  have hs : e.hom ≫ (affineRelation K σ).s = Q.s := by
    apply Sigma.hom_ext (f := affineRelationComponent K ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (affineRelationComponent K) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (affineRelationComponent K) n
    calc
      Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ (e.hom ≫ (affineRelation K σ).s) =
          (Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ e.hom) ≫ (affineRelation K σ).s :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (affineRelationComponent K) (indexEquiv n) ≫ (affineRelation K σ).s :=
        congrArg (fun f ↦ f ≫ (affineRelation K σ).s) hi
      _ = 𝟙 (affineOver K) := affineRelation_s_ι K σ (indexEquiv n)
      _ = Sigma.ι (affineRelationComponent K ∘ indexEquiv) n ≫ Q.s := by
        change 𝟙 (affineOver K) =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ affineOver K) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (affineOver K))) ≫ prod.snd
        simp
  exact isEtaleEquivalenceRelation_of_iso (affineRelation K σ) Q e.symm
    (by rw [← ht]; simp) (by rw [← hs]; simp)

/-- The coproduct of the structure maps `𝔸¹_K ⟶ Spec(K)` is a map of relation schemes. -/
def relationArrow (K : Type u) [Field K] [CharZero K] :
    affineRelationOver K ⟶ specRelationOver K :=
  Limits.Sigma.map fun _ : ℤ ↦ structureHom K

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphism of `𝔸¹_K` is compatible with the two defining maps of the
pre-relations. -/
theorem relationHom_map_hom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    (affineRelation K σ).hom ≫ prod.map (structureHom K) (structureHom K) =
      relationArrow K ≫ (specRelation K σ).hom := by
  apply Sigma.hom_ext
  intro n
  change Sigma.ι (affineRelationComponent K) n ≫
    (Sigma.desc (affineRelationComponentHom K σ) ≫
      prod.map (structureHom K) (structureHom K)) =
    Sigma.ι (affineRelationComponent K) n ≫
      (Limits.Sigma.map (fun _ : ℤ ↦ structureHom K) ≫
        Sigma.desc (specRelationComponentHom K σ))
  rw [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
  dsimp [affineRelationComponentHom, specRelationComponentHom,
    affineRelationComponent, specRelationComponent]
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, prod.lift_fst_assoc]
    rw [prod.lift_fst]
    exact structureHom_equivariant K σ n
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd_assoc]
    rw [prod.lift_snd]
    simp

/-- The morphism of pre-relations induced by `𝔸¹_K ⟶ Spec(K)`, equivariant for the two
`ℤ`-actions. -/
def relationHom (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    PreRelation.Hom (affineRelation K σ) (specRelation K σ) :=
  PreRelation.Hom.ofDefiningMap (structureHom K) (relationArrow K) (relationHom_map_hom K σ)

/-- The object map of `relationHom` is the structure morphism `𝔸¹_K ⟶ Spec(K)`. -/
theorem relationHom_obj (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    (relationHom K σ).obj = structureHom K := rfl

/-- The arrow map of `relationHom` is the coproduct of the structure morphisms. -/
theorem relationHom_arrow (K : Type u) [Field K] [CharZero K] (σ : RingAut K) :
    (relationHom K σ).arrow = relationArrow K := rfl

end AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre
