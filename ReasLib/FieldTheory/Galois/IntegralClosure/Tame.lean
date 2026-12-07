module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import ReasLib.RingTheory.Ideal.Cotangent.Localization
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Galois.IntegralClosure
public import ReasLib.FieldTheory.Galois.IntegralClosure.ResidueField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.LocalRing.Integral
public import ReasLib.RingTheory.Ideal.Cotangent.Inertia.ResidueField
public import ReasLib.RingTheory.Invariant.ResidueField.RootsOfUnity
public import ReasLib.RingTheory.RootsOfUnity.Power

@[expose] public section

/-!
# Tame inertia of a finite Galois extension

For a maximal branch `m` of the integral closure of a discrete valuation ring, the determinant of
the inertia action on `m / m²` gives the canonical tame character.  Its kernel is wild inertia and
its image is the group of roots of unity indexed by the ramification index.

The quotient-facing API exposes an explicit forward homomorphism together with injectivity and
surjectivity.  It deliberately does not choose an inverse from those proof obligations.

@stack 09EE
@stack 0BU3
@stack 0BU4
@stack 0BU5
@stack 0BU8
-/

universe u v w

namespace integralClosure.Tame

open scoped Pointwise

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
variable {L : Type w} [Field L] [Algebra A L] [Algebra K L]
variable [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L]

/-- The residue-field determinant of inertia has order dividing the ramification index. -/
@[stacks 09EE "tame inertia determinant has ramification order"]
theorem det_mem_roots (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (σ : m.inertia Gal(L/K)) :
    Ideal.Cotangent.residueDet m σ ∈
      rootsOfUnity (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
        (integralClosure A L)) m.ResidueField := sorry
-- Proof strategy: raise `σ` to the cardinality of its finite inertia group, apply the monoid hom
-- `Ideal.Cotangent.residueDet m`, and rewrite that cardinality with
-- `Ideal.card_inertia_eq_ramificationIdxIn`; finish with `mem_rootsOfUnity`.

/-- The tame quotient determinant has order dividing the ramification index. -/
@[stacks 09EE "tame quotient determinant has ramification order"]
theorem tameDet_mem_roots (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (τ : m.tameInertia Gal(L/K)) :
    Ideal.Cotangent.tameResidueDet m τ ∈
      rootsOfUnity (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
        (integralClosure A L)) m.ResidueField := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))) τ
  change Ideal.Cotangent.residueDet m σ ∈ _
  exact det_mem_roots (K := K) m σ

/-- The explicit map from tame inertia to roots of unity induced by the tame quotient determinant. -/
@[stacks 09EE, stacks 0BU3, stacks 0BU4 "tame inertia quotient homomorphism"]
noncomputable def quotientHom (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    m.tameInertia Gal(L/K) →*
      rootsOfUnity (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
        (integralClosure A L)) m.ResidueField :=
  Ideal.Cotangent.tameResidueDetRoots m
    (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L))
    (tameDet_mem_roots (K := K) m)

/-- The canonical tame inertia character induced by the quotient homomorphism. -/
@[stacks 09EE, stacks 0BU3, stacks 0BU4 "canonical tame inertia character"]
noncomputable def character (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    m.inertia Gal(L/K) →*
      rootsOfUnity (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
        (integralClosure A L)) m.ResidueField :=
  (quotientHom (K := K) m).comp
    (QuotientGroup.mk'
      ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))))

/-- The tame character has the residue-field determinant as its underlying unit. -/
@[simp, stacks 09EE "tame inertia character evaluation"]
theorem character_coe_apply (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (σ : m.inertia Gal(L/K)) :
    (character (K := K) m σ : m.ResidueFieldˣ) =
      Ideal.Cotangent.residueDet m σ := by
  rfl

include K in
/-- The cotangent space of a maximal branch is one-dimensional. -/
theorem cotangent_finrank (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Module.finrank (integralClosure A L ⧸ m) m.Cotangent = 1 := by
  letI : IsDedekindDomain (integralClosure A L) :=
    integralClosure.isDedekindDomain A K L
  letI : Module.IsTorsionFree A L :=
    Module.IsTorsionFree.trans_faithfulSMul A K L
  have hm : m ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (IsDiscreteValuationRing.not_a_field A) m
  letI : IsDiscreteValuationRing (Localization.AtPrime m) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (integralClosure A L) hm _
  rw [Ideal.Cotangent.finrank_quotientCotangent_eq_localizationAtPrime]
  exact IsLocalRing.finrank_CotangentSpace_eq_one _

/-- The kernel of the tame character is wild inertia inside inertia. -/
@[stacks 09EE, stacks 0BU4 "kernel of the tame inertia character"]
theorem character_ker (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    (character (K := K) m).ker =
      (m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K)) := by
  classical
  have hd : Module.finrank (integralClosure A L ⧸ m) m.Cotangent = 1 :=
    cotangent_finrank (K := K) m
  have hinj : Function.Injective
      (LinearEquiv.det : (m.Cotangent ≃ₗ[integralClosure A L ⧸ m] m.Cotangent) →*
        (integralClosure A L ⧸ m)ˣ) := by
    letI := Ideal.Quotient.field m
    intro f g hfg
    obtain ⟨a, ha, _⟩ := f.toLinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd
    obtain ⟨b, hb, _⟩ := g.toLinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd
    have hab : a = b := by
      have h := congrArg (fun z : (integralClosure A L ⧸ m)ˣ =>
        (z : integralClosure A L ⧸ m)) hfg
      rw [LinearEquiv.coe_det, LinearEquiv.coe_det] at h
      simpa [ha, hb, LinearMap.det_smul, hd] using h
    apply LinearEquiv.toLinearMap_injective
    rw [ha, hb, hab]
  ext σ
  change character (K := K) m σ = 1 ↔ _
  rw [← Ideal.Cotangent.inertiaRepresentation_ker]
  change character (K := K) m σ = 1 ↔
    Ideal.Cotangent.inertiaRepresentation m σ = 1
  constructor
  · intro h
    apply hinj
    apply Units.ext
    apply (Ideal.ResidueField.quotientAlgEquiv (K := ℤ) m).injective
    have h' := congrArg (fun z : rootsOfUnity
      (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L))
      m.ResidueField ↦ (z : m.ResidueFieldˣ)) h
    have hv := congrArg (fun z : m.ResidueFieldˣ => (z : m.ResidueField)) h'
    simpa [Ideal.Cotangent.residueDet, Ideal.Cotangent.inertiaDet] using hv
  · intro h
    apply Subtype.ext
    change Ideal.Cotangent.residueDet m σ = 1
    change Units.map _ (LinearEquiv.det (Ideal.Cotangent.inertiaRepresentation m σ)) = 1
    rw [h, map_one, map_one]

/-- The tame character is surjective onto the roots of unity indexed by the ramification index. -/
@[stacks 09EE, stacks 0BU4 "surjectivity of the tame inertia character"]
theorem character_surjective (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Surjective (character (K := K) m) := sorry
-- Proof strategy: identify the image of `character` with the finite cyclic subgroup generated by
-- the cotangent action.  Compare its cardinality with the ramification index using
-- `Ideal.card_inertia_eq_ramificationIdxIn` and `character_ker`, then use the roots-of-unity card
-- bound to show that this image is the full stated subgroup.

/-- The tame inertia quotient is cyclic. -/
@[stacks 09EE "cyclic tame inertia quotient"]
theorem tameInertia_isCyclic (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    IsCyclic (m.tameInertia Gal(L/K)) := by
  have hinj : Function.Injective (quotientHom (K := K) m) := by
    apply (quotientHom (K := K) m).ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
      ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))) x
    apply (QuotientGroup.eq_one_iff σ).mpr
    rw [← character_ker (K := K) m]
    exact hx
  exact isCyclic_of_injective_ringHom
    (((Units.coeHom m.ResidueField).comp
      (rootsOfUnity _ m.ResidueField).subtype).comp (quotientHom (K := K) m))
    (Units.val_injective.comp (Subtype.coe_injective.comp hinj))

/-- The residue characteristic of a maximal branch agrees with that of the base branch. -/
@[stacks 09EE "base and branch residue characteristics agree"]
theorem ringChar_eq_base (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    ringChar m.ResidueField =
      ringChar (IsLocalRing.maximalIdeal A).ResidueField := by
  letI : Algebra (IsLocalRing.maximalIdeal A).ResidueField m.ResidueField :=
    integralClosure.ResidueField.algebraOfBase m
  exact (Algebra.ringChar_eq (IsLocalRing.maximalIdeal A).ResidueField m.ResidueField).symm

/-- The mod-square congruence subgroup agrees with wild inertia when the branch residue field is
separable over the base residue field. -/
@[stacks 09EE "separable residue-field mod-square wild inertia bridge"]
theorem modSquareInertia_eq_wildInertia_of_isSeparable
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hsep :
      -- Local instance justification (defeq pin): select the canonical base-to-branch residue algebra used by the separability predicate.
      letI : Algebra (IsLocalRing.maximalIdeal A).ResidueField m.ResidueField :=
        integralClosure.ResidueField.algebraOfBase m
      Algebra.IsSeparable
        (IsLocalRing.maximalIdeal A).ResidueField m.ResidueField) :
    m.modSquareInertia Gal(L/K) = m.wildInertia Gal(L/K) := sorry
-- Proof strategy: one inclusion is `Ideal.modSquareInertia_le_wildInertia`.  For the converse,
-- combine trivial residue action with the wild cotangent condition; separability kills the
-- resulting residue derivation, upgrading triviality on `m / m ^ 2` to triviality on the full
-- quotient by `m ^ 2`.

/-- In positive residue characteristic, wild inertia is a group at the residue characteristic. -/
@[stacks 09EE "wild inertia p-group"]
theorem wildInertia_isPGroup_of_char_ne_zero
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hchar : ringChar (IsLocalRing.maximalIdeal A).ResidueField ≠ 0) :
    IsPGroup (ringChar (IsLocalRing.maximalIdeal A).ResidueField)
      (m.wildInertia Gal(L/K)) := sorry
-- Proof strategy: use `ringChar_eq_base` to work in the branch residue characteristic.  Filter
-- wild inertia by its action on successive powers of `m`; each graded quotient embeds in an
-- additive group over the characteristic-`p` residue field, and finite induction shows every
-- element has `p`-power order.  Apply `IsPGroup.iff_orderOf`.

/-- In residue characteristic zero, wild inertia is trivial. -/
@[stacks 09EE "wild inertia trivial in characteristic zero"]
theorem wildInertia_eq_bot_of_char_zero
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hchar : ringChar (IsLocalRing.maximalIdeal A).ResidueField = 0) :
    m.wildInertia Gal(L/K) = ⊥ := sorry
-- Proof strategy: transport characteristic zero to the branch with `ringChar_eq_base`.  The
-- associated-graded characterization makes every wild element a finite-order unipotent action
-- on a characteristic-zero DVR filtration; the only such element is the identity.  Conclude by
-- subgroup extensionality.

/-- In positive residue characteristic, tame inertia has order prime to the residue characteristic. -/
@[stacks 09EE "tame inertia prime-to-characteristic order"]
theorem tameInertiaCard_coprime_ringChar
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hchar : ringChar (IsLocalRing.maximalIdeal A).ResidueField ≠ 0) :
    Nat.Coprime (Nat.card (m.tameInertia Gal(L/K)))
      (ringChar (IsLocalRing.maximalIdeal A).ResidueField) := by
  classical
  have hinj : Function.Injective (quotientHom (K := K) m) := by
    apply (quotientHom (K := K) m).ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
      ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))) x
    apply (QuotientGroup.eq_one_iff σ).mpr
    rw [← character_ker (K := K) m]
    exact hx
  let f := (rootsOfUnity _ m.ResidueField).subtype.comp (quotientHom (K := K) m)
  have hf : Function.Injective f := Subtype.coe_injective.comp hinj
  letI : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  letI : Fintype f.range := Fintype.ofFinite f.range
  have hcard : Nat.card (m.tameInertia Gal(L/K)) = Fintype.card f.range := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_of_bijective f.rangeRestrict
      ⟨fun x y h => hf (congrArg (fun z : f.range => (z : m.ResidueFieldˣ)) h), f.rangeRestrict_surjective⟩
  have hp : (ringChar (IsLocalRing.maximalIdeal A).ResidueField).Prime :=
    (CharP.char_is_prime_or_zero (IsLocalRing.maximalIdeal A).ResidueField _).resolve_right hchar
  apply (hp.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hz : (Fintype.card f.range : m.ResidueField) = 0 := by
    rw [CharP.cast_eq_zero_iff m.ResidueField (ringChar m.ResidueField),
      ringChar_eq_base m, ← hcard]
    exact hdvd
  exact FiniteField.card_cast_subgroup_card_ne_zero f.range hz

/-- The tame inertia order is either in residue characteristic zero or prime to that
characteristic. -/
@[stacks 09EE "tame inertia characteristic dichotomy"]
theorem tameInertiaCard_coprime_or_char_zero
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    ringChar (IsLocalRing.maximalIdeal A).ResidueField = 0 ∨
      Nat.Coprime (Nat.card (m.tameInertia Gal(L/K)))
        (ringChar (IsLocalRing.maximalIdeal A).ResidueField) := by
  by_cases hchar : ringChar (IsLocalRing.maximalIdeal A).ResidueField = 0
  · exact Or.inl hchar
  · exact Or.inr (tameInertiaCard_coprime_ringChar (K := K) m hchar)

/-- The tame inertia order is the prime-to-residue-characteristic part of the ramification
index. In residue characteristic zero, `ordCompl[0] e = e`. -/
@[stacks 09EE "tame inertia has the prime-to-characteristic ramification order"]
theorem tameInertiaCard_eq_ordCompl_ramificationIdx
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Nat.card (m.tameInertia Gal(L/K)) =
      ordCompl[ringChar (IsLocalRing.maximalIdeal A).ResidueField]
        (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
          (integralClosure A L)) := sorry
-- Proof strategy: use `Ideal.card_inertia_eq_ramificationIdxIn` and the cardinality formula for
-- the exact quotient `Ideal.tameExtension m`.  In positive characteristic the wild factor is a
-- power of `p` by `wildInertia_isPGroup_of_char_ne_zero` and the tame factor is coprime to `p`;
-- in characteristic zero use `wildInertia_eq_bot_of_char_zero`.  Finish with the defining
-- arithmetic properties of `Nat.ordCompl`.

/-- The tame inertia character is equivariant for decomposition-group conjugation on roots of
unity in the residue field. -/
@[stacks 0BU5 "tame inertia character conjugation"]
theorem character_conj_compatible
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (τ : MulAction.stabilizer Gal(L/K) m)
    (σ : m.inertia Gal(L/K)) :
    character (K := K) m (Ideal.inertiaConjHom m τ σ) =
      (Ideal.ResidueField.Invariant.rootsOfUnityHom Gal(L/K)
        (IsLocalRing.maximalIdeal A) m
        (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
          (integralClosure A L)) τ)
        (character (K := K) m σ) := sorry
-- Proof strategy: coerce both roots of unity to residue-field units, rewrite the left side with
-- `character_coe_apply` and `Ideal.inertiaConjHom_apply`, and use naturality of the determinant
-- under conjugation.  Rewrite the right action with
-- `Ideal.ResidueField.Invariant.rootsOfUnityHom_apply`.

/-- The quotient homomorphism agrees with the tame character on inertia classes. -/
@[simp, stacks 09EE, stacks 0BU3 "tame inertia quotient map evaluation"]
theorem quotientHom_mk (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (σ : m.inertia Gal(L/K)) :
    quotientHom (K := K) m (QuotientGroup.mk σ) = character (K := K) m σ := by
  rfl

/-- The forward homomorphism from tame inertia to roots of unity is injective. -/
@[stacks 09EE "injectivity of the tame inertia quotient map"]
theorem quotientHom_injective (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Injective (quotientHom (K := K) m) := by
  apply (quotientHom (K := K) m).ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))) x
  apply (QuotientGroup.eq_one_iff σ).mpr
  rw [← character_ker (K := K) m]
  exact hx

/-- The forward homomorphism from tame inertia to roots of unity is surjective. -/
@[stacks 09EE "surjectivity of the tame inertia quotient map"]
theorem quotientHom_surjective (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Surjective (quotientHom (K := K) m) := by
  intro ζ
  obtain ⟨σ, hσ⟩ := character_surjective (K := K) m ζ
  exact ⟨QuotientGroup.mk σ, hσ⟩

/-- The explicit tame-inertia quotient map is bijective. -/
@[stacks 09EE, stacks 0BU3, stacks 0BU4
  "canonical identification of tame inertia with roots of unity"]
theorem quotientHom_bijective (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Bijective (quotientHom (K := K) m) := by
  exact ⟨quotientHom_injective (K := K) m, quotientHom_surjective (K := K) m⟩

/-- The tame inertia order divides the ramification index of the maximal branch. -/
@[stacks 09EE "tame inertia order divides ramification index"]
theorem tameInertiaCard_dvd_ramificationIdx
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Nat.card (m.tameInertia Gal(L/K)) ∣
      Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A)
        (integralClosure A L) := by
  rw [tameInertiaCard_eq_ordCompl_ramificationIdx (K := K) m]
  exact Nat.ordCompl_dvd _ _

/-- The order of the tame inertia quotient at a maximal branch. -/
@[stacks 0BU8 "tame inertia quotient order"]
noncomputable abbrev tameCard (m : Ideal (integralClosure A L)) [m.IsMaximal] : ℕ :=
  Nat.card (m.tameInertia Gal(L/K))

/-- The wild scaling factor in the ramification index. -/
@[stacks 0BU8 "wild scaling factor"]
noncomputable def tameScale (m : Ideal (integralClosure A L)) [m.IsMaximal] : ℕ :=
  Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L) /
    tameCard (K := K) m

/-- The canonical scaled tame inertia character. -/
@[stacks 0BU8 "scaled tame inertia character"]
noncomputable def scaledCharacter
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    m.inertia Gal(L/K) →* rootsOfUnity (tameCard (K := K) m) m.ResidueField :=
  (rootsOfUnity.powMap
      (tameInertiaCard_dvd_ramificationIdx (K := K) m)).comp
    (character (K := K) m)

/-- The scaled character is powering by the wild factor on underlying residue-field units. -/
@[simp, stacks 0BU8 "scaled tame character evaluation"]
theorem scaledCharacter_coe_apply
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (σ : m.inertia Gal(L/K)) :
    (scaledCharacter (K := K) m σ : Units m.ResidueField) =
      (character (K := K) m σ : Units m.ResidueField) ^ tameScale (K := K) m := by
  rfl

/-- The scaled character on the tame quotient, before passing to the quotient isomorphism. -/
@[stacks 0BU8 "scaled tame quotient map"]
noncomputable def scaledQuotientMap
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    m.tameInertia Gal(L/K) →* rootsOfUnity (tameCard (K := K) m) m.ResidueField :=
  (rootsOfUnity.powMap
      (tameInertiaCard_dvd_ramificationIdx (K := K) m)).comp
    (quotientHom (K := K) m)

/-- The scaled quotient map evaluates on a quotient class as the scaled character. -/
@[simp, stacks 0BU8 "scaled quotient map on inertia classes"]
theorem scaledQuotientMap_mk
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (σ : m.inertia Gal(L/K)) :
    scaledQuotientMap (K := K) m (QuotientGroup.mk σ) =
      scaledCharacter (K := K) m σ := by
  rfl

/-- The scaled quotient map is bijective onto the roots of unity of tame order. -/
@[stacks 0BU8 "scaled tame quotient map bijective"]
theorem scaledQuotientMap_bijective
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Bijective (scaledQuotientMap (K := K) m) := by
  let e := Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L)
  let t := tameCard (K := K) m
  let p := ringChar (IsLocalRing.maximalIdeal A).ResidueField
  have ht : t = ordCompl[p] e :=
    tameInertiaCard_eq_ordCompl_ramificationIdx (K := K) m
  have hd : t ∣ e := tameInertiaCard_dvd_ramificationIdx (K := K) m
  have hdiv : e / t = ordProj[p] e := by
    apply Nat.mul_right_cancel (show 0 < t from Nat.card_pos)
    rw [Nat.div_mul_cancel hd, ht, Nat.ordProj_mul_ordCompl_eq_self]
  have hcop : t.Coprime (e / t) := by
    rw [hdiv]
    by_cases hp : p = 0
    · rw [hp, Nat.ordProj_of_not_prime e 0 Nat.not_prime_zero]
      exact Nat.coprime_one_right t
    · exact (tameInertiaCard_coprime_ringChar (K := K) m hp).pow_right _
  have hcard : Nat.card (rootsOfUnity e m.ResidueField) = t :=
    (Nat.card_eq_of_bijective _ (quotientHom_bijective (K := K) m)).symm
  have hpow : Function.Bijective (fun ζ : rootsOfUnity e m.ResidueField => ζ ^ (e / t)) := by
    apply Nat.Coprime.pow_left_bijective
    rw [hcard]
    exact hcop
  have hbij : Function.Bijective (rootsOfUnity.powMap (R := m.ResidueField) hd) := by
    constructor
    · intro x y hxy
      apply hpow.injective
      apply Subtype.ext
      exact congrArg (fun z : rootsOfUnity t m.ResidueField => (z : m.ResidueFieldˣ)) hxy
    · intro y
      have hy : (y : m.ResidueFieldˣ) ∈ rootsOfUnity e m.ResidueField :=
        rootsOfUnity_le_of_dvd hd y.property
      obtain ⟨x, hx⟩ := hpow.surjective ⟨(y : m.ResidueFieldˣ), hy⟩
      exact ⟨x, Subtype.ext
        (congrArg (fun z : rootsOfUnity e m.ResidueField => (z : m.ResidueFieldˣ)) hx)⟩
  exact hbij.comp (quotientHom_bijective (K := K) m)

/-- The scaled character has wild inertia as its kernel. -/
@[stacks 0BU8 "scaled tame character kernel"]
theorem scaledCharacter_ker
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    (scaledCharacter (K := K) m).ker =
      (m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K)) := by
  change ((scaledQuotientMap (K := K) m).comp
    (QuotientGroup.mk' ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))))).ker = _
  rw [MonoidHom.ker_comp_of_injective _ _
    (scaledQuotientMap_bijective (K := K) m).injective, QuotientGroup.ker_mk']

/-- The scaled character is surjective onto the roots of unity of tame order. -/
@[stacks 0BU8 "scaled tame character surjective"]
theorem scaledCharacter_surjective
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Function.Surjective (scaledCharacter (K := K) m) := by
  intro ζ
  obtain ⟨τ, hτ⟩ := (scaledQuotientMap_bijective (K := K) m).surjective ζ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    ((m.wildInertia Gal(L/K)).subgroupOf (m.inertia Gal(L/K))) τ
  exact ⟨σ, hτ⟩

/-- The ramification index is the tame order times the wild scaling factor. -/
@[stacks 0BU8 "ramification index tame-wild factorization"]
theorem tameScale_spec
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L) =
        tameScale (K := K) m * tameCard (K := K) m ∧
      (ringChar m.ResidueField = 0 → tameScale (K := K) m = 1) ∧
      (ringChar m.ResidueField ≠ 0 →
        ∃ s : ℕ, tameScale (K := K) m = ringChar m.ResidueField ^ s) := by
  let e := Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L)
  let p := ringChar (IsLocalRing.maximalIdeal A).ResidueField
  have ht : tameCard (K := K) m = ordCompl[p] e :=
    tameInertiaCard_eq_ordCompl_ramificationIdx (K := K) m
  have hc : 0 < tameCard (K := K) m := Nat.card_pos
  have hmul : ordProj[p] e * tameCard (K := K) m = e := by
    rw [ht, Nat.ordProj_mul_ordCompl_eq_self]
  have hscale : tameScale (K := K) m = ordProj[p] e := by
    apply Nat.mul_right_cancel hc
    change e / tameCard (K := K) m * tameCard (K := K) m = _
    rw [Nat.div_mul_cancel (tameInertiaCard_dvd_ramificationIdx (K := K) m)]
    exact hmul.symm
  refine ⟨(Nat.div_mul_cancel
    (tameInertiaCard_dvd_ramificationIdx (K := K) m)).symm, ?_, ?_⟩
  · intro hchar
    have hp : p = 0 := (ringChar_eq_base m).symm.trans hchar
    rw [hscale, hp]
    exact Nat.ordProj_of_not_prime e 0 Nat.not_prime_zero
  · intro _
    refine ⟨e.factorization p, ?_⟩
    rw [hscale, ringChar_eq_base m]

/-- The ramification index factors as the wild scale times the tame order. -/
@[stacks 0BU8 "ramification index factorization by tame order"]
theorem ramificationIdxIn_eq_tameScale_mul_tameCard
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L) =
      tameScale (K := K) m * tameCard (K := K) m := by
  exact (Nat.div_mul_cancel (tameInertiaCard_dvd_ramificationIdx (K := K) m)).symm

/-- In residue characteristic zero the wild scale is one. -/
@[stacks 0BU8 "wild scale in residue characteristic zero"]
theorem tameScale_eq_one_of_char_zero
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hchar : ringChar m.ResidueField = 0) :
    tameScale (K := K) m = 1 := by
  exact (tameScale_spec (K := K) m).2.1 hchar

/-- In positive residue characteristic the wild scale is a power of that characteristic. -/
@[stacks 0BU8 "wild scale is a residue-characteristic power"]
theorem tameScale_eq_char_pow_of_char_ne_zero
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (hchar : ringChar m.ResidueField ≠ 0) :
    ∃ s : ℕ, tameScale (K := K) m = ringChar m.ResidueField ^ s := by
  exact (tameScale_spec (K := K) m).2.2 hchar

/-- The roots of unity indexed by the ramification index equal those indexed by tame inertia. -/
@[stacks 0BU8 "ramification roots equal tame roots"]
theorem rootsOfUnity_eq_tameCard
    (m : Ideal (integralClosure A L)) [m.IsMaximal] :
    rootsOfUnity
        (Ideal.ramificationIdxIn (IsLocalRing.maximalIdeal A) (integralClosure A L))
        m.ResidueField =
      rootsOfUnity (tameCard (K := K) m) m.ResidueField := by
  rw [ramificationIdxIn_eq_tameScale_mul_tameCard (K := K) m]
  by_cases hchar : ringChar m.ResidueField = 0
  · rw [tameScale_eq_one_of_char_zero (K := K) m hchar, one_mul]
  · obtain ⟨s, hs⟩ := tameScale_eq_char_pow_of_char_ne_zero (K := K) m hchar
    rw [hs]
    haveI : Fact (ringChar m.ResidueField).Prime :=
      ⟨(CharP.char_is_prime_or_zero m.ResidueField _).resolve_right hchar⟩
    ext ζ
    exact mem_rootsOfUnity_prime_pow_mul_iff m.ResidueField _ s _

/-- The canonical decomposition-group action on the scaled character is by conjugation. -/
@[stacks 0BU8 "scaled tame character conjugation"]
theorem scaledCharacter_conj_compatible
    (m : Ideal (integralClosure A L)) [m.IsMaximal]
    (τ : MulAction.stabilizer Gal(L/K) m)
    (σ : m.inertia Gal(L/K)) :
    scaledCharacter (K := K) m (Ideal.inertiaConjHom m τ σ) =
      (Ideal.ResidueField.Invariant.rootsOfUnityHom Gal(L/K)
        (IsLocalRing.maximalIdeal A) m (tameCard (K := K) m) τ)
        (scaledCharacter (K := K) m σ) := by
  apply Subtype.ext
  change (character (K := K) m (Ideal.inertiaConjHom m τ σ) : m.ResidueFieldˣ) ^
    tameScale (K := K) m = _
  rw [character_conj_compatible (K := K) m τ σ]
  letI : Algebra (IsLocalRing.maximalIdeal A).ResidueField m.ResidueField :=
    integralClosure.ResidueField.algebraOfBase m
  apply Units.ext
  change
    (Ideal.ResidueField.Invariant.stabilizerHom Gal(L/K)
      (IsLocalRing.maximalIdeal A) m τ)
        ((character (K := K) m σ : m.ResidueFieldˣ) : m.ResidueField) ^
          tameScale (K := K) m =
    (Ideal.ResidueField.Invariant.stabilizerHom Gal(L/K)
      (IsLocalRing.maximalIdeal A) m τ)
        (((character (K := K) m σ : m.ResidueFieldˣ) : m.ResidueField) ^
          tameScale (K := K) m)
  exact (map_pow _ _ _).symm

end integralClosure.Tame
