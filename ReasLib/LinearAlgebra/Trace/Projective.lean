module

public import ReasLib.LinearAlgebra.Determinant.Projective
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Flat.EquationalCriterion

@[expose] public section

noncomputable section

universe u v

namespace LinearMap.FiniteProjective

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The trace computed in a split finite-free presentation is additive in the
endomorphism. -/
theorem traceOfPresentation_add
    (p : LinearMap.SplitFreePresentation R M) (f g : M →ₗ[R] M) :
    LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ (f + g) ∘ₗ p.pi) =
      LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ f ∘ₗ p.pi) +
        LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ g ∘ₗ p.pi) := by
  rw [LinearMap.add_comp, LinearMap.comp_add, map_add]

/-- The trace computed in a split finite-free presentation is homogeneous in
the endomorphism. -/
theorem traceOfPresentation_smul
    (p : LinearMap.SplitFreePresentation R M) (r : R) (f : M →ₗ[R] M) :
    LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ (r • f) ∘ₗ p.pi) =
      r • LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ f ∘ₗ p.pi) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, map_smul]

/-- The trace of finite-projective endomorphisms computed in a fixed split
finite-free presentation. -/
def traceOfPresentation (p : LinearMap.SplitFreePresentation R M) :
    (M →ₗ[R] M) →ₗ[R] R where
  toFun f := LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ f ∘ₗ p.pi)
  map_add' := traceOfPresentation_add p
  map_smul' := traceOfPresentation_smul p

/-- The trace of an endomorphism computed from a split finite-free presentation
is independent of the presentation. -/
theorem traceOfPresentation_independent
    (p q : LinearMap.SplitFreePresentation R M) (f : M →ₗ[R] M) :
    traceOfPresentation p f = traceOfPresentation q f := by
  let a := p.iota ∘ₗ f ∘ₗ q.pi
  let b := q.iota ∘ₗ p.pi
  have hp : ∀ x : M, p.pi (p.iota x) = x :=
    fun x ↦ congrArg (fun h : M →ₗ[R] M ↦ h x) p.pi_comp_iota
  have hq : ∀ x : M, q.pi (q.iota x) = x :=
    fun x ↦ congrArg (fun h : M →ₗ[R] M ↦ h x) q.pi_comp_iota
  have hab : a ∘ₗ b = p.iota ∘ₗ f ∘ₗ p.pi := by
    ext x
    simp only [a, b, LinearMap.comp_apply, hq]
  have hba : b ∘ₗ a = q.iota ∘ₗ f ∘ₗ q.pi := by
    ext x
    simp only [a, b, LinearMap.comp_apply, hp]
  change LinearMap.trace R _ _ = LinearMap.trace R _ _
  rw [← hab, ← hba]
  exact LinearMap.trace_comp_comm' b a

/-- The basis-free trace linear map on endomorphisms of a finite-projective
module. -/
noncomputable def trace : (M →ₗ[R] M) →ₗ[R] R :=
  traceOfPresentation (LinearMap.splitFreePresentation R M)

/-- The finite-projective trace can be computed in any split finite-free
presentation. -/
theorem trace_apply (p : LinearMap.SplitFreePresentation R M) (f : M →ₗ[R] M) :
    trace f =
      LinearMap.trace R (Fin p.rank → R) (p.iota ∘ₗ f ∘ₗ p.pi) := by
  exact traceOfPresentation_independent (LinearMap.splitFreePresentation R M) p f

/-- On a finite free module, the finite-projective trace agrees with the
ordinary basis-defined trace. -/
theorem trace_eq_trace [Module.Free R M] :
    trace = LinearMap.trace R M := by
  ext f
  let p := LinearMap.splitFreePresentation R M
  rw [trace_apply p]
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext x
  exact congrArg f (LinearMap.congr_fun p.pi_comp_iota x)

end LinearMap.FiniteProjective

namespace Algebra.FiniteProjective

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

/-- The algebra trace of a finite-projective algebra, defined without choosing
a basis. -/
noncomputable def trace : S →ₗ[R] R :=
  LinearMap.FiniteProjective.trace.comp (Algebra.lmul R S).toLinearMap

/-- The finite-projective algebra trace is the finite-projective trace of left
multiplication. -/
theorem trace_apply (s : S) :
    trace R S s = LinearMap.FiniteProjective.trace (Algebra.lmul R S s) := by
  rfl

/-- For a finite free algebra, the finite-projective trace agrees with
`Algebra.trace`. -/
theorem trace_eq_trace [Module.Free R S] :
    trace R S = Algebra.trace R S := by
  unfold trace Algebra.trace
  rw [LinearMap.FiniteProjective.trace_eq_trace]

/-- The basis-free algebra trace, extended by zero outside finite-projective algebras.
This total version keeps complementary modules available without finiteness assumptions;
on finite-projective algebras it is exactly `Algebra.FiniteProjective.trace`. -/
noncomputable def traceOrZero (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] : S →ₗ[R] R := by
  classical
  exact if h : Module.Finite R S ∧ Module.Projective R S then
    @trace R S _ _ _ h.1 h.2 else 0

/-- On its natural domain, the total trace is the finite-projective trace. -/
theorem traceOrZero_eq_trace (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Projective R S] :
    traceOrZero R S = trace R S := by
  classical
  simp [traceOrZero, show Module.Finite R S ∧ Module.Projective R S from
    ⟨inferInstance, inferInstance⟩]

end Algebra.FiniteProjective

namespace Module

/-- A finite flat module over a Noetherian ring is projective. -/
theorem projectiveOfFiniteFlat
    (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M] [Module.Flat R M] :
    Module.Projective R M := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

end Module

end
