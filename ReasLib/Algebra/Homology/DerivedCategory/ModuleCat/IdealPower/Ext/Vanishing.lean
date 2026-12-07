module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Ext.Factorization
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Eventual vanishing of adic Ext restriction

An Ext restriction that factors through a sufficiently deep target stage vanishes when one power
of the ideal annihilates the target.  The strongest statement below chooses the cutoff uniformly
among all targets annihilated by the same power.

@stack 0927
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open Ideal.PowerSubmodule

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IdealPower.ExtRestriction

variable {A : Type u} [CommRing A] [HasExt (ModuleCat.{v} A)]

/-- The Ext restriction maps from the adic stages of the source are eventually zero. -/
@[stacks 0927 "eventual vanishing of adic Ext restriction"]
def EventuallyZero (I : Ideal A) (M N : ModuleCat.{v} A) (p : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, c ≤ n → subtypeExtPrecomp I M N n p = 0

/-- If a target adic stage is zero, postcomposition from that stage is the zero Ext map. -/
@[stacks 0927 "Ext postcomposition from a zero adic stage"]
theorem subtypeExtPostcomp_eq_zero_of_stage_eq_bot
    (I : Ideal A) (M N : ModuleCat.{v} A) (p m : ℕ)
    (hm : stage I N m = ⊥) :
    subtypeExtPostcomp I M N m p = 0 := by
  have hz : ModuleCat.ofHom (subtype I N m) = (0 : stageObj I N m ⟶ N) := by
    ext x
    have hx : (x : N) ∈ (⊥ : Submodule A N) := (le_of_eq hm) x.property
    simpa only [Submodule.mem_bot, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
      LinearMap.zero_apply, subtype, Submodule.subtype_apply] using hx
  ext x
  change x.comp (Ext.mk₀ (ModuleCat.ofHom (subtype I N m))) (add_zero p) = 0
  rw [hz, Ext.mk₀_zero, Ext.comp_zero]

namespace FactorsAt

/-- A single factorization through a zero target stage makes the corresponding restriction zero. -/
@[stacks 0927 "adic Ext factorization through a zero target stage"]
theorem precomp_eq_zero_of_stage_eq_bot
    {I : Ideal A} {M N : ModuleCat.{v} A} {p n m : ℕ}
    (hF : FactorsAt I M N p n m) (hm : stage I N m = ⊥) :
    subtypeExtPrecomp I M N n p = 0 := by
  obtain ⟨D⟩ := hF
  exact D.precomp_eq_zero_of_postcomp_eq_zero
    (subtypeExtPostcomp_eq_zero_of_stage_eq_bot I _ N p m hm)

end FactorsAt

namespace EventuallyFactors

/-- An eventual factorization is zero once its target exponent passes a zero adic stage. -/
@[stacks 0927 "eventual adic Ext factorization past a zero target stage"]
theorem precomp_eq_zero_of_stage_eq_bot
    {I : Ideal A} {M N : ModuleCat.{v} A} {p c m n : ℕ}
    (hF : EventuallyFactors I M N p c) (hm : stage I N m = ⊥)
    (hn : c + m ≤ n) :
    subtypeExtPrecomp I M N n p = 0 := by
  have hcn : c ≤ n := le_trans (Nat.le_add_right c m) hn
  have hmn : m ≤ n - c := (Nat.le_sub_iff_add_le hcn).mpr (by
    simpa [Nat.add_comm] using hn)
  exact (hF n hcn).precomp_eq_zero_of_stage_eq_bot
    (le_antisymm ((stage_antitone I hmn).trans (le_of_eq hm)) bot_le)

/-- An eventual factorization through target stages that eventually vanish is eventually zero. -/
@[stacks 0927 "eventual Ext vanishing from factorization and a zero target stage"]
theorem eventuallyZero_of_stage_eq_bot
    {I : Ideal A} {M N : ModuleCat.{v} A} {p c m : ℕ}
    (hF : EventuallyFactors I M N p c) (hm : stage I N m = ⊥) :
    EventuallyZero I M N p := by
  exact ⟨c + m, fun n hn ↦ hF.precomp_eq_zero_of_stage_eq_bot hm hn⟩

/-- An eventual factorization is eventually zero when one ideal power annihilates the target. -/
@[stacks 0927 "eventual Ext vanishing from factorization and ideal-power annihilation"]
theorem eventuallyZero_of_pow_le_annihilator
    {I : Ideal A} {M N : ModuleCat.{v} A} {p c m : ℕ}
    (hF : EventuallyFactors I M N p c)
    (hm : I ^ m ≤ Module.annihilator A N) :
    EventuallyZero I M N p := by
  exact hF.eventuallyZero_of_stage_eq_bot
    ((Module.pow_le_annihilator_iff_stage_eq_bot I m).mp hm)

/-- An eventual factorization is eventually zero for a uniformly power-annihilated target. -/
@[stacks 0927 "eventual Ext vanishing from factorization and bounded power torsion"]
theorem eventuallyZero_of_isAnnihilatedByPower
    {I : Ideal A} {M N : ModuleCat.{v} A} {p c : ℕ}
    (hF : EventuallyFactors I M N p c)
    (hN : Module.IsAnnihilatedByPower I N) :
    EventuallyZero I M N p := by
  obtain ⟨m, hm⟩ := hN
  exact hF.eventuallyZero_of_pow_le_annihilator hm

end EventuallyFactors

/-- For a fixed annihilating exponent, one vanishing cutoff works for every target module. -/
@[stacks 0927 "uniform vanishing cutoff for adic Ext restriction"]
theorem existsUniformZeroCutoff
    [IsNoetherianRing A] (I : Ideal A) (M : ModuleCat.{v} A) [Module.Finite A M]
    (p m : ℕ) :
    ∃ c : ℕ, ∀ N : ModuleCat.{v} A,
      I ^ m ≤ Module.annihilator A N →
        ∀ n, c ≤ n → subtypeExtPrecomp I M N n p = 0 := by
  obtain ⟨c, hc⟩ := existsEventuallyFactors I M p
  refine ⟨c + m, fun N hm n hn ↦ ?_⟩
  exact (hc N).precomp_eq_zero_of_stage_eq_bot
    ((Module.pow_le_annihilator_iff_stage_eq_bot I m).mp hm) hn

/-- If one power of `I` annihilates the target, adic Ext restriction is eventually zero. -/
@[stacks 0927 "adic Ext vanishing for a power-annihilated target"]
theorem eventuallyZero_of_isAnnihilatedByPower
    [IsNoetherianRing A] (I : Ideal A) (M N : ModuleCat.{v} A) [Module.Finite A M]
    (p : ℕ) (hN : Module.IsAnnihilatedByPower I N) :
    EventuallyZero I M N p := by
  obtain ⟨m, hm⟩ := hN
  obtain ⟨c, hc⟩ := existsUniformZeroCutoff I M p m
  exact ⟨c, hc N hm⟩

/-- Stage-vanishing form of eventual adic Ext restriction vanishing. -/
@[stacks 0927 "adic Ext vanishing from a zero target stage"]
theorem eventuallyZero_of_stage_eq_bot
    [IsNoetherianRing A] (I : Ideal A) (M N : ModuleCat.{v} A) [Module.Finite A M]
    (p m : ℕ) (hm : stage I N m = ⊥) :
    EventuallyZero I M N p := by
  apply eventuallyZero_of_isAnnihilatedByPower I M N p
  exact ⟨m, (Module.pow_le_annihilator_iff_stage_eq_bot I m).mpr hm⟩

/-- A power-annihilated target makes at least one adic Ext restriction map zero. -/
@[stacks 0927 "existence of a zero adic Ext restriction"]
theorem existsZero_of_isAnnihilatedByPower
    [IsNoetherianRing A] (I : Ideal A) (M N : ModuleCat.{v} A) [Module.Finite A M]
    (p : ℕ) (hN : Module.IsAnnihilatedByPower I N) :
    ∃ n : ℕ, subtypeExtPrecomp I M N n p = 0 := by
  obtain ⟨c, hc⟩ := eventuallyZero_of_isAnnihilatedByPower I M N p hN
  exact ⟨c, hc c le_rfl⟩

/-- Lemma 15.102.3 (0927): in positive degree, restriction to some adic stage of a finite source
vanishes when a power of the ideal annihilates the target. -/
@[stacks 0927 "Lemma 15.102.3"]
theorem existsZero_of_pos
    [IsNoetherianRing A] (I : Ideal A) (M N : ModuleCat.{v} A) [Module.Finite A M]
    (p : ℕ) (hp : 0 < p) (hN : Module.IsAnnihilatedByPower I N) :
    ∃ n : ℕ, subtypeExtPrecomp I M N n p = 0 := by
  exact existsZero_of_isAnnihilatedByPower I M N p hN

end CategoryTheory.DerivedCategory.IdealPower.ExtRestriction
