module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally Free Modules

A module over a commutative semiring is locally free if it becomes free after localizing at elements
of a cover of `Spec R`.

## Main definitions

* `Module.LocallyFree` — locally free module.
* `Module.FiniteLocallyFree` — finite locally free module.
* `Module.FiniteLocallyFreeOfRank` — finite locally free of constant rank.
-/

universe u v w

namespace Module

section

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An `R`-module is locally free if some standard-open cover of
`Spec R` trivializes it as a free module after localization. -/
@[stacks 00NW]
class LocallyFree : Prop where
  /-- A standard-open cover on which the localized module is free. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s, Module.Free (Localization.Away f) (LocalizedModule.Away f M)

/-- An `R`-module is finite locally free if some standard-open
cover of `Spec R` trivializes it as a finite free module after localization. -/
@[stacks 00NW]
class FiniteLocallyFree : Prop where
  /-- A standard-open cover on which the localized module is finite free. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s,
        Module.Free (Localization.Away f) (LocalizedModule.Away f M) ∧
          Module.Finite (Localization.Away f) (LocalizedModule.Away f M)

/-- An `R`-module is finite locally free of rank `r` if some
standard-open cover identifies each localization with `(Localization.Away f)^r`. -/
@[stacks 00NW]
class FiniteLocallyFreeOfRank (r : ℕ) : Prop where
  /-- A standard-open cover on which the localized module has constant rank `r`. -/
  exists_standardOpen_cover :
    ∃ s : Set R, Ideal.span s = ⊤ ∧
      ∀ f ∈ s,
        Nonempty
          ((LocalizedModule.Away f M) ≃ₗ[Localization.Away f] (Fin r → Localization.Away f))

namespace FiniteLocallyFree

/-- A finite locally free module is locally free. -/
theorem locallyFree (h : FiniteLocallyFree R M) : LocallyFree R M :=
  ⟨by
    obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
    exact ⟨s, hs, fun f hf ↦ (hsf f hf).1⟩⟩

/-- Finite local freeness supplies local freeness to typeclass search. -/
instance instLocallyFree [FiniteLocallyFree R M] : LocallyFree R M :=
  FiniteLocallyFree.locallyFree R M inferInstance

end FiniteLocallyFree

namespace LocallyFree

/-- Local freeness transports from the target of an `R`-linear equivalence to its source. -/
theorem of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (h : LocallyFree R N) :
    LocallyFree R M := by
  obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
  refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
  let e' := IsLocalizedModule.mapEquiv (.powers f)
    (LocalizedModule.mkLinearMap (.powers f) M)
    (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
  letI := hsf f hf
  exact Module.Free.of_equiv e'.symm

/-- Local freeness is invariant under an `R`-linear equivalence. -/
theorem iff_of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    LocallyFree R M ↔ LocallyFree R N :=
  ⟨fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) N)
        (LocalizedModule.mkLinearMap (.powers f) M) (Localization.Away f) e.symm
      letI := hsf f hf
      exact Module.Free.of_equiv e'.symm,
    fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) M)
        (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
      letI := hsf f hf
      exact Module.Free.of_equiv e'.symm⟩

end LocallyFree

namespace FiniteLocallyFreeOfRank

/-- A finite free module is finite locally free of rank equal to its `Module.finrank`. -/
@[stacks 00NW "finite free modules are finite locally free"]
theorem of_finite_free [Module.Free R M] [Module.Finite R M] :
    FiniteLocallyFreeOfRank R M (Module.finrank R M) := sorry

/-- A finite locally free module of specified rank is finite locally free. -/
theorem finiteLocallyFree {r : ℕ} (h : FiniteLocallyFreeOfRank R M r) :
    FiniteLocallyFree R M := by
  obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
  refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
  obtain ⟨e⟩ := hsf f hf
  letI : Module.Free (Localization.Away f)
      (LocalizedModule.Away f M) := Module.Free.of_equiv e.symm
  letI : Module.Finite (Localization.Away f)
      (LocalizedModule.Away f M) := Module.Finite.equiv e.symm
  exact ⟨inferInstance, inferInstance⟩

/-- Finite local freeness of a fixed rank transports from the target of an `R`-linear
equivalence to its source. -/
theorem of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N] {r : ℕ}
    (e : M ≃ₗ[R] N) (h : FiniteLocallyFreeOfRank R N r) :
    FiniteLocallyFreeOfRank R M r := by
  obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
  refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
  obtain ⟨eN⟩ := hsf f hf
  let e' := IsLocalizedModule.mapEquiv (.powers f)
    (LocalizedModule.mkLinearMap (.powers f) M)
    (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
  exact ⟨e'.trans eN⟩

/-- Finite local freeness of a fixed rank is invariant under an `R`-linear equivalence. -/
theorem iff_of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N] {r : ℕ}
    (e : M ≃ₗ[R] N) :
    FiniteLocallyFreeOfRank R M r ↔ FiniteLocallyFreeOfRank R N r :=
  ⟨fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      obtain ⟨eM⟩ := hsf f hf
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) N)
        (LocalizedModule.mkLinearMap (.powers f) M) (Localization.Away f) e.symm
      exact ⟨e'.trans eM⟩,
    fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      obtain ⟨eN⟩ := hsf f hf
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) M)
        (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
      exact ⟨e'.trans eN⟩⟩

/-- The free rank-one module over a commutative semiring is finite locally free of rank one. -/
instance instSelf : FiniteLocallyFreeOfRank R R 1 :=
  by
    simpa only [CommSemiring.finrank_self] using
      (of_finite_free (R := R) (M := R))

end FiniteLocallyFreeOfRank

namespace FiniteLocallyFree

/-- Finite local freeness transports from the target of an `R`-linear equivalence to its source. -/
theorem of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) (h : FiniteLocallyFree R N) :
    FiniteLocallyFree R M := by
  obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
  refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
  let e' := IsLocalizedModule.mapEquiv (.powers f)
    (LocalizedModule.mkLinearMap (.powers f) M)
    (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
  obtain ⟨hfree, hfinite⟩ := hsf f hf
  letI := hfree
  letI := hfinite
  exact ⟨Module.Free.of_equiv e'.symm, Module.Finite.equiv e'.symm⟩

/-- Finite local freeness is invariant under an `R`-linear equivalence. -/
theorem iff_of_linearEquiv {N : Type w} [AddCommMonoid N] [Module R N]
    (e : M ≃ₗ[R] N) :
    FiniteLocallyFree R M ↔ FiniteLocallyFree R N :=
  ⟨fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) N)
        (LocalizedModule.mkLinearMap (.powers f) M) (Localization.Away f) e.symm
      obtain ⟨hfree, hfinite⟩ := hsf f hf
      letI := hfree
      letI := hfinite
      exact ⟨Module.Free.of_equiv e'.symm, Module.Finite.equiv e'.symm⟩,
    fun h ↦ by
      obtain ⟨s, hs, hsf⟩ := h.exists_standardOpen_cover
      refine ⟨⟨s, hs, fun f hf ↦ ?_⟩⟩
      let e' := IsLocalizedModule.mapEquiv (.powers f)
        (LocalizedModule.mkLinearMap (.powers f) M)
        (LocalizedModule.mkLinearMap (.powers f) N) (Localization.Away f) e
      obtain ⟨hfree, hfinite⟩ := hsf f hf
      letI := hfree
      letI := hfinite
      exact ⟨Module.Free.of_equiv e'.symm, Module.Finite.equiv e'.symm⟩⟩

/-- The regular module over a commutative semiring is finite locally free. -/
instance instSelf : FiniteLocallyFree R R :=
  FiniteLocallyFreeOfRank.finiteLocallyFree (R := R) (M := R)
    (FiniteLocallyFreeOfRank.instSelf (R := R))

end FiniteLocallyFree

end

end Module
