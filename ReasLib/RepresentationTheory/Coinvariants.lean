module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Coinvariants of a module over a monoid algebra

Coinvariants are the quotient by the coefficient-ring span of the action relations.
The coefficient ring need not be commutative.
-/

@[expose] public section

noncomputable section

universe u v w x

open scoped MonoidAlgebra

namespace MonoidAlgebra

variable (Λ : Type u) (G : Type v) (P : Type w)
variable [Ring Λ] [Monoid G] [AddCommGroup P]
variable [Module (Λ[G]) P] [Module Λ P]

/-- The relation submodule spanned by the differences `single g 1 • p - p`. -/
def Coinvariants.ker : Submodule Λ P :=
  Submodule.span Λ
    (Set.range fun gp : G × P ↦ (single gp.1 (1 : Λ) : Λ[G]) • gp.2 - gp.2)

/-- The coinvariants of a monoid-algebra module are the quotient by its action relations. -/
def Coinvariants : Type w :=
  P ⧸ Coinvariants.ker Λ G P

namespace Coinvariants

/-- Coinvariants inherit the additive group structure of the quotient. -/
instance instAddCommGroup : AddCommGroup (Coinvariants Λ G P) :=
  inferInstanceAs (AddCommGroup (P ⧸ ker Λ G P))

/-- Coinvariants inherit the coefficient-ring module structure of the quotient. -/
instance instModule : Module Λ (Coinvariants Λ G P) :=
  inferInstanceAs (Module Λ (P ⧸ ker Λ G P))

/-- Each difference between a monoid translate and its original vector is a relation. -/
theorem sub_mem_ker (g : G) (p : P) :
    (single g (1 : Λ) : Λ[G]) • p - p ∈ ker Λ G P := by
  apply Submodule.subset_span
  exact ⟨(g, p), rfl⟩

/-- The canonical coefficient-linear quotient map to coinvariants. -/
def mk : P →ₗ[Λ] Coinvariants Λ G P :=
  Submodule.mkQ (ker Λ G P)

/-- The quotient map sends a vector to its quotient class. -/
theorem mk_apply (p : P) : mk Λ G P p = Submodule.Quotient.mk p := by
  rfl

/-- Two vectors have the same coinvariant class exactly when their difference is a relation. -/
theorem mk_eq_iff {p q : P} :
    mk Λ G P p = mk Λ G P q ↔ p - q ∈ ker Λ G P := by
  exact Submodule.Quotient.eq (ker Λ G P)

/-- A vector has zero coinvariant class exactly when it belongs to the relation submodule. -/
theorem mk_eq_zero {p : P} : mk Λ G P p = 0 ↔ p ∈ ker Λ G P := by
  change Submodule.Quotient.mk p = 0 ↔ p ∈ ker Λ G P
  exact Submodule.Quotient.mk_eq_zero (ker Λ G P)

/-- Every coinvariant class has a representative. -/
theorem mk_surjective : Function.Surjective (mk Λ G P) := by
  change Function.Surjective (Submodule.mkQ (ker Λ G P))
  exact Submodule.mkQ_surjective (ker Λ G P)

/-- Monoid elements act trivially on coinvariant classes. -/
theorem mk_smul (g : G) (p : P) :
    mk Λ G P ((single g (1 : Λ) : Λ[G]) • p) = mk Λ G P p := by
  apply (mk_eq_iff Λ G P).2
  exact sub_mem_ker Λ G P g p

/-- A proposition about coinvariants follows from its truth on all representatives. -/
theorem induction_on {motive : Coinvariants Λ G P → Prop} (x : Coinvariants Λ G P)
    (h : ∀ p : P, motive (mk Λ G P p)) : motive x := by
  obtain ⟨p, rfl⟩ := mk_surjective Λ G P x
  exact h p

/-- An invariant linear map annihilates the relation submodule. -/
theorem lift_ker_le {M : Type x} [AddCommGroup M] [Module Λ M] (f : P →ₗ[Λ] M)
    (hf : ∀ g : G, ∀ p : P, f ((single g (1 : Λ) : Λ[G]) • p) = f p) :
    ker Λ G P ≤ LinearMap.ker f := by
  change Submodule.span Λ (Set.range fun gp : G × P ↦
    (single gp.1 (1 : Λ) : Λ[G]) • gp.2 - gp.2) ≤ LinearMap.ker f
  rw [Submodule.span_le]
  rintro _ ⟨⟨g, p⟩, rfl⟩
  change f ((single g (1 : Λ) : Λ[G]) • p - p) = 0
  rw [map_sub, hf]
  exact sub_self (f p)

/-- An invariant coefficient-linear map descends to coinvariants. -/
def lift {M : Type x} [AddCommGroup M] [Module Λ M] (f : P →ₗ[Λ] M)
    (hf : ∀ g : G, ∀ p : P, f ((single g (1 : Λ) : Λ[G]) • p) = f p) :
    Coinvariants Λ G P →ₗ[Λ] M :=
  Submodule.liftQ (ker Λ G P) f (lift_ker_le Λ G P f hf)

/-- Descent evaluates on a representative as the original invariant map. -/
theorem lift_mk {M : Type x} [AddCommGroup M] [Module Λ M] (f : P →ₗ[Λ] M)
    (hf : ∀ g : G, ∀ p : P, f ((single g (1 : Λ) : Λ[G]) • p) = f p) (p : P) :
    lift Λ G P f hf (mk Λ G P p) = f p := by
  rw [mk_apply]
  rfl

/-- Descent composed with the quotient map is the original invariant map. -/
theorem lift_comp_mk {M : Type x} [AddCommGroup M] [Module Λ M] (f : P →ₗ[Λ] M)
    (hf : ∀ g : G, ∀ p : P, f ((single g (1 : Λ) : Λ[G]) • p) = f p) :
    (lift Λ G P f hf).comp (mk Λ G P) = f := by
  exact Submodule.liftQ_mkQ (ker Λ G P) f (lift_ker_le Λ G P f hf)

/-- Linear maps out of coinvariants agree when their compositions with the quotient map agree. -/
theorem hom_ext {M : Type x} [AddCommGroup M] [Module Λ M]
    {f g : Coinvariants Λ G P →ₗ[Λ] M}
    (h : f.comp (mk Λ G P) = g.comp (mk Λ G P)) : f = g := by
  ext x
  obtain ⟨p, rfl⟩ := mk_surjective Λ G P x
  exact LinearMap.congr_fun h p

/-- Coinvariants of a finite module over a finite monoid algebra are finite over the coefficient ring. -/
instance instFinite [Finite G] [IsScalarTower Λ (Λ[G]) P] [Module.Finite (Λ[G]) P] :
    Module.Finite Λ (Coinvariants Λ G P) := by
  letI : Module.Finite Λ (Λ[G]) := inferInstance
  letI : Module.Finite Λ P := Module.Finite.trans (Λ[G]) P
  exact Module.Finite.of_surjective (mk Λ G P) (mk_surjective Λ G P)

/-- Coinvariants of a finite projective module over a finite monoid algebra are projective. -/
instance instProjective [Finite G] [IsScalarTower Λ (Λ[G]) P]
    [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P] :
    Module.Projective Λ (Coinvariants Λ G P) := by
  let ε : Λ[G] →+* Λ :=
    MonoidAlgebra.liftNCRingHom (RingHom.id Λ)
      ({ toFun := fun _ : G => (1 : Λ)
         map_one' := rfl
         map_mul' := by intro; simp } : G →* Λ) (by simp)
  have hsmul (r : Λ) (x : Λ[G]) :
      r • x = (single 1 r : Λ[G]) * x := by
    ext g
    simp [MonoidAlgebra.coeff_single_one_mul]
  let εl : Λ[G] →ₗ[Λ] Λ :=
    { toFun := ε
      map_add' := ε.map_add
      map_smul' := by
        intro r x
        rw [hsmul]
        rw [map_mul]
        simp [ε] }
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective (Λ[G]) P).out
  let a : (P →₀ Λ[G]) →ₗ[Λ] (P →₀ Λ) :=
    Finsupp.mapRange.linearMap εl
  let sr : P →ₗ[Λ] (P →₀ Λ[G]) := LinearMap.restrictScalars Λ s
  have ha (g : G) (z : P →₀ Λ[G]) :
      a ((single g (1 : Λ) : Λ[G]) • z) = a z := by
    ext p
    simp only [a, Finsupp.mapRange.linearMap_apply]
    change ε ((single g (1 : Λ) : Λ[G]) * z p) = ε (z p)
    rw [map_mul]
    simp [ε]
  let f : P →ₗ[Λ] (P →₀ Λ) := a.comp sr
  have hf (g : G) (p : P) : f ((single g (1 : Λ) : Λ[G]) • p) = f p := by
    simp only [f, LinearMap.comp_apply, sr, LinearMap.restrictScalars_apply, map_smul]
    exact ha g (s p)
  let t : Coinvariants Λ G P →ₗ[Λ] (P →₀ Λ) := lift Λ G P f hf
  let u : Coinvariants Λ G P →ₗ[Λ] ((Coinvariants Λ G P) →₀ Λ) :=
    (Finsupp.lmapDomain Λ Λ (mk Λ G P)).comp t
  have hlin (c : Λ[G]) (p : P) :
      mk Λ G P (c • p) = ε c • mk Λ G P p := by
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c d hc hd => simp [add_smul, hc, hd, map_add, add_smul]
    | single g r =>
      rw [show (single g r : Λ[G]) = r • single g (1 : Λ) by
        ext; simp [hsmul]]
      have hsp : (r • single g (1 : Λ)) • p =
          r • ((single g (1 : Λ) : Λ[G]) • p) := smul_assoc r _ _
      rw [hsp, (mk Λ G P).map_smul, mk_smul]
      have he : ε (r • single g (1 : Λ)) = r := by
        rw [hsmul, map_mul]
        simp [ε]
      rw [he]
  have hsum (z : P →₀ Λ[G]) :
      mk Λ G P (Finsupp.linearCombination Λ[G] id z) =
        Finsupp.linearCombination Λ (fun p : P => mk Λ G P p) (a z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
    | single p c =>
      simpa [a, Finsupp.mapRange.linearMap_apply, εl] using hlin c p
  refine Module.projective_def'.2 ⟨u, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := mk_surjective Λ G P x
  simp only [LinearMap.comp_apply, u, t, lift_mk, f, sr,
    LinearMap.restrictScalars_apply]
  change Finsupp.linearCombination Λ id
      (Finsupp.mapDomain (mk Λ G P) (a (s p))) =
    mk Λ G P p
  rw [Finsupp.linearCombination_mapDomain]
  calc
    Finsupp.linearCombination Λ (id ∘ mk Λ G P) (a (s p)) =
        mk Λ G P (Finsupp.linearCombination Λ[G] id (s p)) := by
      rw [show id ∘ mk Λ G P = (fun p : P => mk Λ G P p) by rfl]
      exact (hsum (s p)).symm
    _ = mk Λ G P p := congrArg (mk Λ G P) (hs p)

/-- Coinvariants of a finite projective module over a finite monoid algebra are finite projective. -/
theorem finiteProjective [Finite G] [IsScalarTower Λ (Λ[G]) P]
    [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P] :
    Module.FiniteProjective Λ (Coinvariants Λ G P) := by
  exact ⟨inferInstance, inferInstance⟩

end Coinvariants

end MonoidAlgebra
