module

public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Depth

@[expose] public section

/-!
# Cohen-Macaulay Modules

A finite module over a Noetherian local ring is Cohen-Macaulay if it is zero or its depth
equals the Krull dimension of its support.

## Main definitions

* `Module.CohenMacaulay` — the local CM condition, including the zero module.
* `Module.LocallyCohenMacaulay` — the global CM condition (CM at all primes).

@stack 00N3
@stack 0AAH
-/

universe u v

section

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

namespace Module

/-- A finite module over a Noetherian local ring is Cohen-Macaulay when it is zero or the
Krull dimension of its support equals its depth. The zero case is explicit because its
support dimension is `⊥` whereas its depth is `⊤`. This convention includes zero
localizations in Stacks tag `0AAG`. -/
@[stacks 00N3]
class CohenMacaulay (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : Prop extends Module.Finite R M where
  subsingleton_or_supportDim_eq_moduleDepth :
    Subsingleton M ∨ supportDim R M = .some (moduleDepth R M)

/-- A module is Cohen-Macaulay exactly when it is finite and either zero or of depth equal
to its support dimension. -/
theorem cohenMacaulay_iff :
    CohenMacaulay R M ↔ Module.Finite R M ∧
      (Subsingleton M ∨ supportDim R M = .some (moduleDepth R M)) := by
  constructor
  · intro h
    exact ⟨h.toFinite, h.subsingleton_or_supportDim_eq_moduleDepth⟩
  · rintro ⟨hfinite, hCM⟩
    exact { toFinite := hfinite, subsingleton_or_supportDim_eq_moduleDepth := hCM }

/-- The zero module is Cohen-Macaulay. -/
instance CohenMacaulay.of_subsingleton [Subsingleton M] : CohenMacaulay R M where
  subsingleton_or_supportDim_eq_moduleDepth := Or.inl inferInstance

/-- For a nonzero Cohen-Macaulay module, support dimension equals depth. -/
theorem CohenMacaulay.supportDim_eq_moduleDepth {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (h : CohenMacaulay R M) [Nontrivial M] :
    supportDim R M = .some (moduleDepth R M) :=
  h.subsingleton_or_supportDim_eq_moduleDepth.resolve_left
    (not_subsingleton_iff_nontrivial.mpr inferInstance)

/-- Every field is Cohen-Macaulay as a module over itself. -/
instance CohenMacaulay.selfOfField (K : Type u) [Field K] : CohenMacaulay K K := sorry

end Module

end

section

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

namespace Module

/-- A finite module over a Noetherian ring is Cohen-Macaulay if, for every prime `𝔭`, the
localization `M_𝔭` is a Cohen-Macaulay module over `R_𝔭`. -/
@[stacks 0AAH]
class LocallyCohenMacaulay (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : Prop extends Module.Finite R M where
  localizedModule_cohenMacaulay :
    ∀ p : PrimeSpectrum R,
      Module.CohenMacaulay (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal M)

/-- A module is locally Cohen-Macaulay exactly when it is finite and every prime localization is
Cohen-Macaulay. -/
theorem locallyCohenMacaulay_iff :
    LocallyCohenMacaulay R M ↔
      Module.Finite R M ∧
        ∀ p : PrimeSpectrum R,
          Module.CohenMacaulay (Localization.AtPrime p.asIdeal)
            (LocalizedModule.AtPrime p.asIdeal M) := by
  constructor
  · intro h
    exact ⟨h.toFinite, h.localizedModule_cohenMacaulay⟩
  · rintro ⟨hfinite, hCM⟩
    exact { toFinite := hfinite, localizedModule_cohenMacaulay := hCM }

/-- The zero module is locally Cohen-Macaulay, including at primes outside its support. -/
instance LocallyCohenMacaulay.of_subsingleton [Subsingleton M] :
    LocallyCohenMacaulay R M where
  localizedModule_cohenMacaulay _ := inferInstance

/-- Every field is locally Cohen-Macaulay as a module over itself. -/
instance LocallyCohenMacaulay.selfOfField (K : Type u) [Field K] :
    LocallyCohenMacaulay K K := sorry

end Module

end
