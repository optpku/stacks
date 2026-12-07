module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Ring
public import ReasLib.RingTheory.CohenMacaulay.Module.Local
public import ReasLib.RingTheory.CohenMacaulay.RegularSequence
public import ReasLib.RingTheory.RegularLocalRing.Parameters.Properties

@[expose] public section

/-!
# Cohen--Macaulayness of Regular Rings

@stack 00NQ

This leaf records the two canonical directions from regularity to
Cohen--Macaulayness.  The local statement concerns the self-module of a
regular local ring; the global statement packages its primewise consequence
for a regular ring.
-/

universe u

namespace Module.CohenMacaulay

variable {R : Type u} [CommRing R]

/-- The self-module of a regular local ring is Cohen--Macaulay. -/
@[stacks 00NQ "regular local ring self-module is Cohen-Macaulay"]
theorem self_of_isRegularLocalRing [IsRegularLocalRing R] :
    Module.CohenMacaulay R R := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
    letI := hR
    infer_instance
  | inr hR =>
    letI := hR
    have hbot : ringKrullDim R ≠ ⊥ := by
      rw [← Module.supportDim_self_eq_ringKrullDim]
      exact Module.supportDim_ne_bot_of_nontrivial R R
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hdlt : (d : WithBot ℕ∞) < ⊤ := by
      rw [hd]
      exact ringKrullDim_lt_top (R := R)
    have hfinite : d ≠ ⊤ := by
      exact_mod_cast hdlt.ne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinite
    have hdim : ringKrullDim R = (n : WithBot ℕ∞) := by
      exact hd.symm.trans (congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) hn.symm)
    obtain ⟨x, hx⟩ :=
      (IsRegularLocalRing.iff_exists_regularSystemOfParameters hdim).mp inferInstance
    apply Module.CohenMacaulay.of_isRegular_of_length_eq_ringKrullDim
      (IsLocalRing.IsRegularSystemOfParameters.isRegular hx)
    simpa only [List.length_ofFn, hdim]

/-- A regular local ring supplies the canonical Cohen--Macaulay structure on
its self-module. -/
@[stacks 00NQ "regular local ring self-module is Cohen-Macaulay"]
instance instSelfOfIsRegularLocalRing [IsRegularLocalRing R] :
    Module.CohenMacaulay R R :=
  self_of_isRegularLocalRing (R := R)

end Module.CohenMacaulay

namespace CohenMacaulayRing

variable {R : Type u} [CommRing R]

/-- A regular ring is Cohen--Macaulay, obtained by applying the regular-local
self-module statement at every prime. -/
@[stacks 00NQ "regular rings are Cohen-Macaulay"]
theorem of_isRegularRing (hR : IsRegularRing R) : CohenMacaulayRing R := by
  letI : IsNoetherianRing R := hR.toIsNoetherian
  refine { toIsNoetherian := hR.toIsNoetherian, toLocallyCohenMacaulay := ?_ }
  refine { localizedModule_cohenMacaulay := ?_ }
  intro p
  let L := Localization.AtPrime p.asIdeal
  let e : LocalizedModule.AtPrime p.asIdeal R ≃ₗ[L] L :=
    (IsLocalizedModule.iso p.asIdeal.primeCompl
      (Algebra.linearMap R L)).extendScalarsOfIsLocalization
        p.asIdeal.primeCompl L
  letI : IsRegularLocalRing L := hR.isRegularLocalRing_localization p.asIdeal
  letI : Module.CohenMacaulay L L :=
    Module.CohenMacaulay.self_of_isRegularLocalRing
  exact Module.CohenMacaulay.of_linearEquiv e.symm

/-- Regularity supplies the canonical Cohen--Macaulay ring structure in the
forward direction. -/
@[stacks 00NQ "regular rings are Cohen-Macaulay"]
instance instOfIsRegularRing [IsRegularRing R] : CohenMacaulayRing R :=
  of_isRegularRing inferInstance

end CohenMacaulayRing
