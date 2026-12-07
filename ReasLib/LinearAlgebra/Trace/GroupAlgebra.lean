module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient.FiniteProjective

/-!
# G-trace of a finite projective group-ring module

The identity-coefficient map on `Λ[G]` induces an additive map
`ε : (Λ[G])♮ →+ Λ♮`. Composing it with the finite-projective trace gives
the G-trace of an endomorphism of a finite projective left `Λ[G]`-module.
-/

@[expose] public section

noncomputable section

universe u v w

open Ring
open scoped MonoidAlgebra Ring

namespace MonoidAlgebra

variable {Λ : Type u} {G : Type v} [Ring Λ] [Group G]

/-- The additive map sending a group-ring element to its coefficient at the identity. -/
def coeffOne : Λ[G] →+ Λ :=
  (Finsupp.applyAddHom (1 : G)).comp coeffAddEquiv.toAddMonoidHom

/-- The identity-coefficient map evaluates a group-ring element at the identity. -/
theorem coeffOne_apply (x : Λ[G]) : coeffOne x = x.coeff 1 := by
  rfl

/-- The identity-coefficient map sends the identity basis element with coefficient `r` to `r`. -/
theorem coeffOne_single_one (r : Λ) : coeffOne (single (1 : G) r) = r := by
  simp [coeffOne]

/-- The identity-coefficient map vanishes on off-identity basis elements. -/
theorem coeffOne_single_of_ne {g : G} (hg : g ≠ 1) (r : Λ) :
    coeffOne (single g r) = 0 := by
  simp [coeffOne, hg]

/-- The identity-coefficient map composed with the canonical projection to `Λ♮`. -/
def epsilonPre : Λ[G] →+ Λ♮ :=
  CommutatorQuotient.mk.comp coeffOne

/-- The pre-descent map sends a group-ring element to the class of its identity coefficient. -/
theorem epsilonPre_apply (x : Λ[G]) :
    epsilonPre x = CommutatorQuotient.mk (x.coeff 1) := by
  rfl

/-- The identity-coefficient map vanishes on additive ring commutators. -/
theorem epsilonPre_commutatorAddSubgroup_le_ker :
    Ring.commutatorAddSubgroup (Λ[G]) ≤
      (epsilonPre : Λ[G] →+ Λ♮).ker := by
  intro x hx
  have hcomm : ∀ a b : Λ[G], epsilonPre ⁅a, b⁆ = 0 := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => intro b; simp [lie_def]
    | add a a' ha ha' =>
        intro b
        have h : ⁅a + a', b⁆ = ⁅a, b⁆ + ⁅a', b⁆ := by
          simp [lie_def, add_mul, mul_add, sub_eq_add_neg, add_assoc, add_left_comm,
            add_comm]
        rw [h, map_add, ha b, ha' b, add_zero]
    | single g r =>
        intro b
        induction b using MonoidAlgebra.induction_linear with
        | zero => simp [lie_def]
        | add b b' hb hb' =>
            have h : ⁅single g r, b + b'⁆ = ⁅single g r, b⁆ + ⁅single g r, b'⁆ := by
              simp [lie_def, add_mul, mul_add, sub_eq_add_neg, add_assoc, add_left_comm,
                add_comm]
            rw [h, map_add, hb, hb', add_zero]
        | single h s =>
            by_cases gh : g * h = 1
            · have hg : h * g = 1 := by
                calc
                  h * g = h * (g * h) * h⁻¹ := by simp [mul_assoc]
                  _ = 1 := by rw [gh]; simp
              rw [epsilonPre_apply]
              change CommutatorQuotient.mk ((⁅single g r, single h s⁆ : Λ[G]).coeff 1) = 0
              have hc : (⁅single g r, single h s⁆ : Λ[G]).coeff 1 = r * s - s * r := by
                simp [lie_def, gh, hg]
              rw [hc]
              exact CommutatorQuotient.mk_lie r s
            · have hg : h * g ≠ 1 := by
                intro h1
                apply gh
                calc
                  g * h = g * (h * g) * g⁻¹ := by simp [mul_assoc]
                  _ = 1 := by rw [h1]; simp
              rw [epsilonPre_apply]
              change CommutatorQuotient.mk ((⁅single g r, single h s⁆ : Λ[G]).coeff 1) = 0
              have hc : (⁅single g r, single h s⁆ : Λ[G]).coeff 1 = 0 := by
                simp [lie_def, gh, hg]
              rw [hc]
              exact (CommutatorQuotient.mk : Λ →+ Λ♮).map_zero
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
      rcases hy with ⟨a, b, rfl⟩
      rw [AddMonoidHom.mem_ker]
      exact hcomm a b
  | zero =>
      rw [AddMonoidHom.mem_ker]
      exact (epsilonPre : Λ[G] →+ Λ♮).map_zero
  | add y z hy hz iy iz =>
      rw [AddMonoidHom.mem_ker] at iy iz ⊢
      rw [(epsilonPre : Λ[G] →+ Λ♮).map_add, iy, iz, add_zero]
  | neg y hy iy =>
      rw [AddMonoidHom.mem_ker] at iy ⊢
      rw [(epsilonPre : Λ[G] →+ Λ♮).map_neg, iy, neg_zero]

/-- The additive map `ε : (Λ[G])♮ →+ Λ♮` induced by the identity-coefficient map. -/
noncomputable def epsilon : (Λ[G])♮ →+ Λ♮ :=
  QuotientAddGroup.lift (Ring.commutatorAddSubgroup (Λ[G])) epsilonPre
    epsilonPre_commutatorAddSubgroup_le_ker

/-- On representatives, `ε` recovers the identity-coefficient map into `Λ♮`. -/
theorem epsilon_mk (x : Λ[G]) :
    epsilon (CommutatorQuotient.mk x) = epsilonPre x := by
  rfl

/-- An additive map `(Λ[G])♮ →+ Λ♮` that recovers the class of the identity
coefficient on representatives equals `epsilon`. -/
theorem epsilon_unique (φ : (Λ[G])♮ →+ Λ♮)
    (h : ∀ x, φ (CommutatorQuotient.mk x) = CommutatorQuotient.mk (x.coeff 1)) :
    φ = epsilon := by
  apply AddMonoidHom.ext
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
      change φ (CommutatorQuotient.mk x) = epsilon (CommutatorQuotient.mk x)
      rw [h, epsilon_mk, epsilonPre_apply]

end MonoidAlgebra

/-- A finite module over a finite group ring is finite over its coefficient ring. -/
theorem Module.Finite.of_restrictScalars_monoidAlgebra
    (Λ : Type u) (G : Type v) (P : Type w) [Ring Λ] [Group G] [Finite G]
    [AddCommGroup P] [Module (Λ[G]) P] [Module Λ P] [IsScalarTower Λ (Λ[G]) P]
    [Module.Finite (Λ[G]) P] : Module.Finite Λ P := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Module.Finite Λ (Λ[G]) :=
    Module.Finite.equiv (MonoidAlgebra.basis G Λ).equivFun.symm
  exact Module.Finite.trans (Λ[G]) P

/-- A projective module over a finite group ring is projective over its coefficient ring. -/
theorem Module.Projective.of_restrictScalars_monoidAlgebra
    (Λ : Type u) (G : Type v) (P : Type w) [Ring Λ] [Group G] [Finite G]
    [AddCommGroup P] [Module (Λ[G]) P] [Module Λ P] [IsScalarTower Λ (Λ[G]) P]
    [Module.Projective (Λ[G]) P] : Module.Projective Λ P := by
  letI : Module.Free Λ (Λ[G]) := Module.Free.of_basis (MonoidAlgebra.basis G Λ)
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective (Λ[G]) P).out
  exact Module.Projective.of_split (s.restrictScalars Λ)
    ((Finsupp.linearCombination (Λ[G]) (id : P → P)).restrictScalars Λ)
    (by ext p; exact hs p)

namespace LinearMap.FiniteProjective

variable {Λ : Type u} {G : Type v} [Ring Λ] [Group G]
variable {P : Type w} [AddCommGroup P] [Module (Λ[G]) P]
variable [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]

/-- The G-trace of an endomorphism of a finite projective left `Λ[G]`-module,
as an additive map into `Λ♮`. -/
noncomputable def traceG : Module.End (Λ[G]) P →+ Λ♮ :=
  MonoidAlgebra.epsilon.comp
    (traceNatural : Module.End (Λ[G]) P →+ (Λ[G])♮)

/-- The G-trace is `ε` of the finite-projective trace over `Λ[G]`. -/
theorem traceG_apply (f : Module.End (Λ[G]) P) :
    traceG f = MonoidAlgebra.epsilon
      ((traceNatural : Module.End (Λ[G]) P →+ (Λ[G])♮) f) := by
  rfl

/-- The finite-projective trace over the coefficient ring of a finite group ring,
computed by restricting scalars on an endomorphism of a finite projective module. -/
noncomputable def traceNatural_restrictScalars
    {Λ : Type u} {G : Type v} {P : Type w}
    [Ring Λ] [Group G] [Finite G]
    [AddCommGroup P] [Module (Λ[G]) P] [Module Λ P] [IsScalarTower Λ (Λ[G]) P]
    [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]
    (f : Module.End (Λ[G]) P) : Λ♮ :=
  -- Local instance justification (proof-local temporary data): Fix the group in the derived finiteness fact, since the conclusion cannot infer it.
  letI : Module.Finite Λ P := Module.Finite.of_restrictScalars_monoidAlgebra Λ G P
  -- Local instance justification (proof-local temporary data): Fix the group in the derived projectivity fact, since the conclusion cannot infer it.
  letI : Module.Projective Λ P := Module.Projective.of_restrictScalars_monoidAlgebra Λ G P
  traceNatural (f.restrictScalars Λ)

/-- The trace comparison on a standard finite free group-ring module. -/
private theorem traceNatural_restrictScalars_free_groupAlgebra {Λ : Type u} {G : Type v} [Ring Λ] [Group G] [Fintype G]
    {n : ℕ} (f : Module.End (Λ[G]) (Fin n → Λ[G])) :
    LinearMap.FiniteProjective.traceNatural_restrictScalars f =
      Nat.card G • LinearMap.FiniteProjective.traceG f := by
  classical
  letI : Module.Free Λ (Λ[G]) := Module.Free.of_basis (MonoidAlgebra.basis G Λ)
  letI : Module.Finite Λ (Fin n → Λ[G]) :=
    Module.Finite.of_restrictScalars_monoidAlgebra Λ G (Fin n → Λ[G])
  let e : (Fin n → Λ[G]) ≃ₗ[Λ] ((Σ _ : Fin n, G) → Λ) :=
    (LinearEquiv.piCongrRight fun _ : Fin n => (MonoidAlgebra.basis G Λ).equivFun).trans
      (LinearEquiv.piCurry Λ (fun (_ : Fin n) (_ : G) => Λ)).symm
  have he (x : Fin n → Λ[G]) (i : Fin n) (g : G) : e x ⟨i, g⟩ = (x i).coeff g := rfl
  have hes (i : Fin n) (g : G) :
      e.symm (Pi.single ⟨i, g⟩ 1) = Pi.single i (MonoidAlgebra.single g 1) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext ⟨j, h⟩
    rw [he]
    by_cases hij : i = j
    · subst j
      simp [Pi.single_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_comm]
    · simp [Pi.single_apply, hij, Ne.symm hij]
  have hf (i : Fin n) (g : G) :
      (f (Pi.single i (MonoidAlgebra.single g 1)) i).coeff g =
        (f (Pi.single i 1) i).coeff 1 := by
    have hv : Pi.single i (MonoidAlgebra.single g 1) =
        (MonoidAlgebra.single g 1 : Λ[G]) • Pi.single i 1 := by
      ext j
      by_cases h : i = j
      · subst j; simp
      · simp [Pi.single_apply, h, Ne.symm h]
    rw [hv, map_smul]
    simp
  have ht : LinearMap.FiniteProjective.traceNatural (f.restrictScalars Λ) =
      LinearMap.FiniteProjective.traceNatural
        (e.toLinearMap ∘ₗ f.restrictScalars Λ ∘ₗ e.symm.toLinearMap) := by
    rw [← LinearMap.comp_assoc, LinearMap.FiniteProjective.traceNatural_comp_comm
      (e.toLinearMap ∘ₗ f.restrictScalars Λ) e.symm.toLinearMap]
    congr 1
    ext x
    simp
  unfold LinearMap.FiniteProjective.traceNatural_restrictScalars
  rw [ht, LinearMap.FiniteProjective.traceNatural_free]
  unfold LinearMap.FiniteProjective.traceG
  simp only [AddMonoidHom.comp_apply]
  rw [LinearMap.FiniteProjective.traceNatural_free]
  rw [LinearMap.traceNatural_apply, LinearMap.traceNatural_apply]
  change CommutatorQuotient.mk
      (∑ x : Σ _ : Fin n, G, e (f (e.symm (Pi.single x 1))) x) =
    Nat.card G • MonoidAlgebra.epsilon (CommutatorQuotient.mk
      (∑ i : Fin n, f (Pi.single i 1) i))
  simp only [hes, he, hf, MonoidAlgebra.epsilon_mk, MonoidAlgebra.epsilonPre_apply]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ]
  rw [← Finset.smul_sum, Nat.card_eq_fintype_card]
  simp [map_sum, map_nsmul, MonoidAlgebra.coeff_sum]

/-- The trace over the coefficient ring of an endomorphism of a finite projective
group-ring module is the group cardinality times its G-trace in the additive
commutator quotient. -/
theorem traceNatural_eq_card_smul_traceG
    {Λ : Type u} {G : Type v} {P : Type w}
    [Ring Λ] [Group G] [Finite G]
    [AddCommGroup P] [Module (Λ[G]) P] [Module Λ P] [IsScalarTower Λ (Λ[G]) P]
    [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]
    (f : Module.End (Λ[G]) P) :
    traceNatural_restrictScalars f = Nat.card G • traceG f := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Module.Finite Λ P := Module.Finite.of_restrictScalars_monoidAlgebra Λ G P
  letI : Module.Projective Λ P := Module.Projective.of_restrictScalars_monoidAlgebra Λ G P
  obtain ⟨n, pi, iota, _, _, hs⟩ := Module.Finite.exists_comp_eq_id_of_projective (Λ[G]) P
  letI : Module.Finite Λ (Fin n → Λ[G]) :=
    Module.Finite.of_restrictScalars_monoidAlgebra Λ G (Fin n → Λ[G])
  letI : Module.Projective Λ (Fin n → Λ[G]) :=
    Module.Projective.of_restrictScalars_monoidAlgebra Λ G (Fin n → Λ[G])
  have ht : LinearMap.FiniteProjective.traceNatural (f.restrictScalars Λ) =
      LinearMap.FiniteProjective.traceNatural ((iota ∘ₗ f ∘ₗ pi).restrictScalars Λ) := by
    have hc := LinearMap.FiniteProjective.traceNatural_comp_comm
      (iota.restrictScalars Λ ∘ₗ f.restrictScalars Λ) (pi.restrictScalars Λ)
    have hh : pi.restrictScalars Λ ∘ₗ (iota.restrictScalars Λ ∘ₗ f.restrictScalars Λ) =
        f.restrictScalars Λ := by
      ext p
      exact congrArg (fun q : Module.End (Λ[G]) P => q (f p)) hs
    rw [hh] at hc
    exact hc.symm
  change LinearMap.FiniteProjective.traceNatural (f.restrictScalars Λ) = _
  rw [ht]
  change LinearMap.FiniteProjective.traceNatural_restrictScalars (iota ∘ₗ f ∘ₗ pi) = _
  rw [traceNatural_restrictScalars_free_groupAlgebra]
  congr 1
  unfold LinearMap.FiniteProjective.traceG
  simp only [AddMonoidHom.comp_apply]
  rw [LinearMap.FiniteProjective.traceNatural_eq_split pi iota hs f]
  rw [LinearMap.FiniteProjective.traceNatural_free]

end LinearMap.FiniteProjective
