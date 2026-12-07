module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.Algebra.Ring.CharZero.ULift
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction

/-!
# Affine line modulo integer translation

The affine line over a characteristic-zero field carries the translation action of
`ℤ`, with étale equivalence relation `R = ∐_{n : ℤ} U` and `j(n, x) = (x + n, x)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AffineSpace
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient

/-- The base scheme `S = Spec k`. -/
abbrev base (k : Type u) [Field k] [CharZero k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The base scheme is the spectrum of `k`. -/
theorem base_eq (k : Type u) [Field k] [CharZero k] :
    base k = Spec (CommRingCat.of k) := rfl

/-- The affine line `U = 𝔸¹_k` as a scheme over `S`. -/
def cover (k : Type u) [Field k] [CharZero k] : Over (base k) :=
  asOver (𝔸(ULift.{u} (Fin 1); base k)) (base k)

/-- The underlying scheme of the cover is the relative affine line. -/
theorem cover_left (k : Type u) [Field k] [CharZero k] :
    (cover k).left = 𝔸(ULift.{u} (Fin 1); base k) := rfl

/-- The structure morphism of the cover is the canonical projection of affine space. -/
theorem cover_hom (k : Type u) [Field k] [CharZero k] :
    (cover k).hom = 𝔸(ULift.{u} (Fin 1); base k) ↘ base k := rfl

/-- The affine line over a field is quasi-compact. -/
instance instCompactSpace_cover (k : Type u) [Field k] [CharZero k] :
    CompactSpace (cover k).left := by
  letI : IsAffine (base k) := by dsimp [base]; infer_instance
  change CompactSpace (𝔸(ULift.{u} (Fin 1); base k))
  apply Scheme.compactSpace_of_isAffine

/-- Translation by `n` on the underlying affine line, sending a point `x` to `x + n`. -/
abbrev translateLeft (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    𝔸(ULift.{u} (Fin 1); base k) ⟶ 𝔸(ULift.{u} (Fin 1); base k) :=
  homOfVector (𝔸(ULift.{u} (Fin 1); base k) ↘ base k) fun i : ULift.{u} (Fin 1) ↦
    coord (base k) i + (n : Γ(𝔸(ULift.{u} (Fin 1); base k), ⊤))

/-- Translation by `n` commutes with the structure morphism of the affine line. -/
theorem translate_w (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    translateLeft k n ≫ 𝔸(ULift.{u} (Fin 1); base k) ↘ base k =
      𝔸(ULift.{u} (Fin 1); base k) ↘ base k := homOfVector_over _ _

/-- Translation by `n` as an automorphism of the affine line over `S`. -/
def translate (k : Type u) [Field k] [CharZero k] (n : ℤ) : cover k ⟶ cover k :=
  (translateLeft k n).asOver (base k)

/-- The underlying scheme morphism of `translate k n` is `translateLeft k n`. -/
theorem translate_left (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    (translate k n).left = translateLeft k n := rfl

/-- Translation by zero is the identity. -/
theorem translate_zero (k : Type u) [Field k] [CharZero k] :
    translate k 0 = 𝟙 (cover k) := by
  apply Over.OverMorphism.ext
  change translateLeft k 0 = 𝟙 _
  apply AffineSpace.hom_ext
  · simp [translateLeft]
  · intro i
    simp [translateLeft]

/-- Translation is a homomorphism from `(ℤ, +)` to automorphisms of the cover. -/
theorem translate_add (k : Type u) [Field k] [CharZero k] (m n : ℤ) :
    translate k (m + n) = translate k m ≫ translate k n := by
  apply Over.OverMorphism.ext
  change translateLeft k (m + n) = translateLeft k m ≫ translateLeft k n
  apply AffineSpace.hom_ext
  · simp [translateLeft]
  · intro i
    rw [Scheme.Hom.comp_appTop]
    simp [translateLeft]
    push_cast
    ring

/-- Translation by `n` is inverted by translation by `-n`. -/
theorem translate_neg (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    translate k n ≫ translate k (-n) = 𝟙 (cover k) := by
  apply Over.OverMorphism.ext
  change translateLeft k n ≫ translateLeft k (-n) = 𝟙 _
  apply AffineSpace.hom_ext
  · simp [translateLeft]
  · intro i
    rw [Scheme.Hom.comp_appTop]
    simp [translateLeft]

/-- The `n`-th summand of the relation scheme is a copy of the affine line. -/
def relationComponent (k : Type u) [Field k] [CharZero k] : ℤ → Over (base k) :=
  fun _ ↦ cover k

/-- Every relation summand is the cover `U`. -/
theorem relationComponent_eq (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    relationComponent k n = cover k := rfl

/-- The component of `j` on the summand indexed by `n` is `(x ↦ x + n, id)`. -/
def relationComponentHom (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    relationComponent k n ⟶ cover k ⨯ cover k :=
  prod.lift (translate k n) (𝟙 (cover k))

/-- The component map on the `n`-th summand is the pair `(translate n, 𝟙)`. -/
theorem relationComponentHom_eq (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    relationComponentHom k n = prod.lift (translate k n) (𝟙 (cover k)) := rfl

/-- The relation scheme `R = ∐_{n : ℤ} U` as an object over `S`. -/
def relationOver (k : Type u) [Field k] [CharZero k] : Over (base k) :=
  ∐ relationComponent k

/-- The underlying object of `relationOver` is the coproduct of copies of `U`. -/
theorem relationOver_eq (k : Type u) [Field k] [CharZero k] :
    relationOver k = ∐ relationComponent k := rfl

/-- The morphism `j : R ⟶ U ×_S U`, whose `n`-th component is `(x ↦ x + n, id)`. -/
def relationHom (k : Type u) [Field k] [CharZero k] :
    relationOver k ⟶ cover k ⨯ cover k :=
  Sigma.desc (relationComponentHom k)

/-- The defining map of the relation is the coproduct fold of the component maps. -/
theorem relationHom_eq (k : Type u) [Field k] [CharZero k] :
    relationHom k = Sigma.desc (relationComponentHom k) := rfl

/-- The pre-relation on `U` over `S` with source `R` and defining map `j`. -/
def preRelation (k : Type u) [Field k] [CharZero k] : PreRelation (cover k) :=
  PreRelation.ofHom (relationHom k)

/-- The defining arrow of `preRelation k` is `relationHom k`. -/
theorem preRelation_hom (k : Type u) [Field k] [CharZero k] :
    (preRelation k).hom = relationHom k := rfl

/-- The first projection of the relation, restricted to the `n`-th summand, is translation by `n`. -/
theorem preRelation_t_ι (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    Sigma.ι (relationComponent k) n ≫ (preRelation k).t = translate k n := by
  change Sigma.ι (relationComponent k) n ≫ Sigma.desc (relationComponentHom k) ≫ prod.fst = _
  rw [Sigma.ι_desc_assoc]
  simp [relationComponentHom, prod.lift_fst]

/-- The second projection of the relation, restricted to the `n`-th summand, is the identity. -/
theorem preRelation_s_ι (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    Sigma.ι (relationComponent k) n ≫ (preRelation k).s = 𝟙 (cover k) := by
  change Sigma.ι (relationComponent k) n ≫ Sigma.desc (relationComponentHom k) ≫ prod.snd = _
  rw [Sigma.ι_desc_assoc]
  simp [relationComponentHom, prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- A translation inducing the identity on the residue field of a fixed point is trivial.
This verifies the freeness condition in Stacks, Tag 02Z2, directly on the affine coordinate. -/
theorem eq_zero_of_translate_residueFieldAut_eq_id (k : Type u) [Field k] [CharZero k] (n : ℤ)
    {x : (cover k).left} (hx : translateLeft k n x = x)
    (h : ((cover k).left.residueFieldCongr hx.symm).hom ≫
      (translateLeft k n).residueFieldMap x = 𝟙 _) : n = 0 := by
  let X := (cover k).left
  have hc : CharZero (X.residueField x) := by
    let f : CommRingCat.of k ⟶ X.residueField x :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (cover k).hom.appTop ≫ X.Γevaluation x
    exact (RingHom.charZero_iff f.hom.injective).mp inferInstance
  letI := hc
  have he : X.Γevaluation x ≫
      (X.residueFieldCongr hx.symm).hom = X.Γevaluation (translateLeft k n x) := by
    have heval : ∀ {a b : X} (e : a = b),
        X.Γevaluation a ≫ (X.residueFieldCongr e).hom = X.Γevaluation b := by
      intro a b e
      subst b
      simp
    exact heval hx.symm
  have hnat : X.Γevaluation (translateLeft k n x) ≫
      (translateLeft k n).residueFieldMap x =
        (translateLeft k n).appTop ≫ X.Γevaluation x :=
    Scheme.Γevaluation_naturality (translateLeft k n) x
  rw [← he, Category.assoc, h, Category.comp_id] at hnat
  have hv := ConcreteCategory.congr_hom hnat (coord (base k) (ULift.up 0))
  change X.Γevaluation x (coord (base k) (ULift.up 0)) =
    X.Γevaluation x ((translateLeft k n).appTop (coord (base k) (ULift.up 0))) at hv
  simp only [translateLeft, homOfVector_appTop_coord, map_add, map_intCast] at hv
  have hn : (n : X.residueField x) = 0 := add_left_cancel (hv.symm.trans (add_zero _).symm)
  exact Int.cast_eq_zero.mp hn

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

set_option backward.isDefEq.respectTransparency false in
/-- Integer translation on the affine line over a characteristic-zero field is an étale
equivalence relation. -/
instance instIsEtaleEquivalenceRelation_preRelation (k : Type u) [Field k] [CharZero k] :
    (preRelation k).IsEtaleEquivalenceRelation := by
  let ρ : Multiplicative (ULift.{u} ℤ) →* Aut (cover k) :=
    { toFun n :=
        { hom := translate k n.toAdd.down
          inv := translate k (-n.toAdd.down)
          hom_inv_id := translate_neg k n.toAdd.down
          inv_hom_id := by simpa using translate_neg k (-n.toAdd.down) }
      map_one' := by
        apply CategoryTheory.Aut.ext
        exact translate_zero k
      map_mul' := by
        intro m n
        apply CategoryTheory.Aut.ext
        change translate k (m.toAdd.down + n.toAdd.down) = _
        rw [CategoryTheory.Aut.Aut_mul_def]
        change translate k (m.toAdd.down + n.toAdd.down) =
          translate k n.toAdd.down ≫ translate k m.toAdd.down
        rw [← translate_add]
        simp [add_comm] }
  haveI : PreRelation.IsResidueFieldFree ρ := ⟨by
    intro x n hn hx h
    have hzero : n.toAdd.down = 0 :=
      eq_zero_of_translate_residueFieldAut_eq_id k n.toAdd.down hx h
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
  let e : Q.left ≅ (preRelation k).left :=
    Sigma.reindex indexEquiv (relationComponent k)
  have ht : e.hom ≫ (preRelation k).t = Q.t := by
    apply Sigma.hom_ext (f := relationComponent k ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (relationComponent k) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (relationComponent k) n
    calc
      Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ (e.hom ≫ (preRelation k).t) =
          (Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ e.hom) ≫ (preRelation k).t :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (relationComponent k) (indexEquiv n) ≫ (preRelation k).t :=
        congrArg (fun f ↦ f ≫ (preRelation k).t) hi
      _ = translate k n.toAdd.down := preRelation_t_ι k (indexEquiv n)
      _ = Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ Q.t := by
        change translate k n.toAdd.down =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ cover k) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (cover k))) ≫ prod.fst
        simp [ρ]
  have hs : e.hom ≫ (preRelation k).s = Q.s := by
    apply Sigma.hom_ext (f := relationComponent k ∘ indexEquiv)
    intro n
    have hi : Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ e.hom =
        Sigma.ι (relationComponent k) (indexEquiv n) :=
      Sigma.ι_reindex_hom indexEquiv (relationComponent k) n
    calc
      Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ (e.hom ≫ (preRelation k).s) =
          (Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ e.hom) ≫ (preRelation k).s :=
        (Category.assoc _ _ _).symm
      _ = Sigma.ι (relationComponent k) (indexEquiv n) ≫ (preRelation k).s :=
        congrArg (fun f ↦ f ≫ (preRelation k).s) hi
      _ = 𝟙 (cover k) := preRelation_s_ι k (indexEquiv n)
      _ = Sigma.ι (relationComponent k ∘ indexEquiv) n ≫ Q.s := by
        change 𝟙 (cover k) =
          Sigma.ι (fun _ : Multiplicative (ULift.{u} ℤ) ↦ cover k) n ≫
            Sigma.desc (fun g ↦ prod.lift (ρ g).hom (𝟙 (cover k))) ≫ prod.snd
        simp
  exact isEtaleEquivalenceRelation_of_iso (preRelation k) Q e.symm
    (by rw [← ht]; simp) (by rw [← hs]; simp)

end AlgebraicGeometry.AlgebraicSpace.AffineLineQuotient
