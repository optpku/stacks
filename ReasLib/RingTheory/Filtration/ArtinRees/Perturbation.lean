module

public import ReasLib.RingTheory.Filtration.ArtinRees.LinearMap
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Perturbing exact complexes under Artin-Rees bounds

@stack 07VE

Sufficiently high-order perturbations preserve an Artin-Rees bound, and over a finite module with
the ideal in the Jacobson radical they preserve exactness.
-/

open scoped Pointwise
open LinearMap

universe u v w x

variable {A : Type u} [CommRing A]
variable {L : Type v} [AddCommGroup L] [Module A L]
variable {M : Type w} [AddCommGroup M] [Module A M]
variable {N : Type x} [AddCommGroup N] [Module A N]
variable {I : Ideal A} {c : ℕ}
variable {f f' : L →ₗ[A] M} {g g' : M →ₗ[A] N}

namespace LinearMap.IsArtinReesBound

/-- A map whose range has order `s` raises every adic order by `s`. -/
theorem map_pow_smul_le_of_range_le
    {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (u : P →ₗ[A] Q) {s : ℕ}
    (hu : range u ≤ I ^ s • (⊤ : Submodule A Q)) (r : ℕ) :
    (I ^ r • (⊤ : Submodule A P)).map u ≤ I ^ (r + s) • ⊤ := by
  rw [Submodule.map_smul'', Submodule.map_top, pow_add, Submodule.mul_smul]
  exact smul_mono_right _ hu

/-- The finite adjustment argument for a perturbed complex: a preimage of
order `n + c` differs from an image of `f'` by an element of order `n`. -/
theorem preimage_pow_le_range_sup_of_congr_mod_pow
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) (n : ℕ) :
    Submodule.comap g' (I ^ (n + c) • ⊤) ≤ range f' ⊔ I ^ n • ⊤ := by
  have step (r : ℕ) (hr : r < n) (x : M)
      (hx : x ∈ I ^ r • (⊤ : Submodule A M))
      (hxg : g' x ∈ I ^ (n + c) • (⊤ : Submodule A N)) :
      ∃ y ∈ I ^ (r + 1) • (⊤ : Submodule A M), x - y ∈ range f' := by
    have hdiff : (g' - g) x ∈ I ^ (r + c + 1) • (⊤ : Submodule A N) := by
      simpa only [Nat.add_assoc] using
        map_pow_smul_le_of_range_le (g' - g) hgg' r (Submodule.mem_map_of_mem hx)
    have hxg' : g' x ∈ I ^ (r + c + 1) • (⊤ : Submodule A N) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega : r + c + 1 ≤ n + c)) hxg
    have hgx : g x ∈ I ^ (r + c + 1) • (⊤ : Submodule A N) := by
      simpa only [LinearMap.sub_apply, sub_sub_cancel] using
        (I ^ (r + c + 1) • (⊤ : Submodule A N)).sub_mem hxg' hdiff
    obtain ⟨a, ha, hga⟩ := Submodule.mem_map.mp
      (hg (r + c + 1) (by omega) ⟨mem_range_self g x, hgx⟩)
    have ha' : a ∈ I ^ (r + 1) • (⊤ : Submodule A M) := by
      simpa only [show r + c + 1 - c = r + 1 by omega] using ha
    have hxfa : x - a ∈ range f := by
      rw [← hexact.linearMap_ker_eq]
      change g (x - a) = 0
      rw [map_sub, hga, sub_self]
    have hlift : x - a ∈ (I ^ (r - c) • (⊤ : Submodule A L)).map f := by
      by_cases hcr : c ≤ r
      · exact hf r hcr ⟨hxfa, (I ^ r • (⊤ : Submodule A M)).sub_mem hx
          (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ r)) ha')⟩
      · simpa [Nat.sub_eq_zero_of_le (by omega : r ≤ c)] using hxfa
    obtain ⟨b, hb, hfb⟩ := Submodule.mem_map.mp hlift
    have hdf : (f' - f) b ∈ I ^ (r + 1) • (⊤ : Submodule A M) :=
      Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (by omega : r + 1 ≤ (r - c) + (c + 1)))
        (map_pow_smul_le_of_range_le (f' - f) hff' (r - c)
          (Submodule.mem_map_of_mem hb))
    refine ⟨x - f' b, ?_, ⟨b, by abel⟩⟩
    have heq : x - f' b = a - (f' - f) b := by
      simp only [LinearMap.sub_apply]
      rw [hfb]
      abel
    rw [heq]
    exact (I ^ (r + 1) • (⊤ : Submodule A M)).sub_mem ha' hdf
  intro x hx
  have iter : ∀ r, r ≤ n → ∃ y ∈ I ^ r • (⊤ : Submodule A M),
      g' y = g' x ∧ x - y ∈ range f' := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨x, by simp, rfl, by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨y, hy, hgy, hxy⟩ := ih (by omega)
      have hgy' : g' y ∈ I ^ (n + c) • (⊤ : Submodule A N) := by
        rw [hgy]
        exact hx
      obtain ⟨z, hz, hyz⟩ := step r (by omega) y hy hgy'
      have hg'z : g' z = g' y := by
        obtain ⟨b, hb⟩ := hyz
        have hbzero := LinearMap.congr_fun hcomplex' b
        change g' (f' b) = 0 at hbzero
        rw [hb, map_sub] at hbzero
        exact (sub_eq_zero.mp hbzero).symm
      refine ⟨z, hz, hg'z.trans hgy, ?_⟩
      simpa only [sub_add_sub_cancel] using (range f').add_mem hxy hyz
  obtain ⟨y, hy, _, hxy⟩ := iter n le_rfl
  exact Submodule.mem_sup.mpr ⟨x - y, hxy, y, hy, sub_add_cancel _ _⟩

/-- An exact complex retains the Artin-Rees bound on its second map after a compatible
perturbation modulo `I ^ (c + 1)`. -/
@[stacks 07VE "Artin-Rees bound under perturbation"]
theorem of_exact_of_congr_mod_pow
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hcomplex' : g'.comp f' = 0) :
    g'.IsArtinReesBound I c := by
  intro n hn y hy
  obtain ⟨x, rfl⟩ := hy.1
  have hx : x ∈ Submodule.comap g' (I ^ ((n - c) + c) • ⊤) := by
    change g' x ∈ I ^ ((n - c) + c) • (⊤ : Submodule A N)
    rw [Nat.sub_add_cancel hn]
    exact hy.2
  have h := preimage_pow_le_range_sup_of_congr_mod_pow
    hf hg hexact hff' hgg' hcomplex' (n - c) hx
  obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := hb
  refine Submodule.mem_map.mpr ⟨z, hz, ?_⟩
  have hzero := LinearMap.congr_fun hcomplex' a
  change g' (f' a) = 0 at hzero
  rw [← hbz, map_add, hzero, zero_add]

end LinearMap.IsArtinReesBound

namespace Function.Exact

/-- A sufficiently high-order perturbation of an exact complex remains exact when its middle
module is finite and the controlling ideal lies in the Jacobson radical. -/
@[stacks 07VE "exactness under Artin-Rees perturbation"]
theorem of_congr_mod_pow_and_artinRees
    [IsNoetherianRing A] [Module.Finite A M]
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hI : I ≤ Ring.jacobson A) (hcomplex' : g'.comp f' = 0) :
    Function.Exact f' g' := by
  apply LinearMap.exact_of_comp_of_mem_range hcomplex'
  intro x hx
  have hq : (range f').mkQ x ∈
      (⨅ n : ℕ, I ^ n • ⊤ : Submodule A (M ⧸ range f')) := by
    rw [Submodule.mem_iInf]
    intro n
    have hxpre : x ∈ Submodule.comap g' (I ^ (n + c) • ⊤) := by
      change g' x ∈ I ^ (n + c) • (⊤ : Submodule A N)
      rw [hx]
      exact Submodule.zero_mem _
    have h := LinearMap.IsArtinReesBound.preimage_pow_le_range_sup_of_congr_mod_pow
      hf hg hexact hff' hgg' hcomplex' n hxpre
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h
    have hmap : (I ^ n • (⊤ : Submodule A M)).map (range f').mkQ =
        I ^ n • (⊤ : Submodule A (M ⧸ range f')) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [← hyz, map_add]
    have hyzero : (range f').mkQ y = 0 := by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hy
    rw [hyzero, zero_add, ← hmap]
    exact Submodule.mem_map_of_mem hz
  have hzero : (range f').mkQ x = 0 := by
    have hkrull := I.iInf_pow_smul_eq_bot_of_le_jacobson (M := M ⧸ range f') (by simpa only [Ideal.jacobson_bot] using hI)
    rw [hkrull] at hq
    simpa only [Submodule.mem_bot] using hq
  simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hzero

end Function.Exact

section Source

variable [hA : IsNoetherianRing A]
variable [hL : Module.Finite A L] [hM : Module.Finite A M] [hN : Module.Finite A N]

include hA hL hM hN in
/-- Lemma 15.4.1 (1): under the finite Noetherian setup of the source, the same constant `c`
works in Artin-Rees for the perturbed second map `g'`. -/
@[stacks 07VE "(1), perturbed Artin-Rees bound"]
theorem LinearMap.IsArtinReesBound.perturb_of_finite_exact
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hI : I ≤ Ring.jacobson A) (hcomplex' : g'.comp f' = 0) :
    g'.IsArtinReesBound I c := by
  exact hf.of_exact_of_congr_mod_pow hg hexact hff' hgg' hcomplex'

include hA hL hM hN in
/-- Lemma 15.4.1 (2): under the finite Noetherian setup of the source, the perturbed complex
`L ⟶ M ⟶ N` remains exact. -/
@[stacks 07VE "(2), exact perturbed complex"]
theorem Function.Exact.perturb_of_finite_artinRees
    (hf : f.IsArtinReesBound I c) (hg : g.IsArtinReesBound I c)
    (hexact : Function.Exact f g)
    (hff' : range (f' - f) ≤ I ^ (c + 1) • (⊤ : Submodule A M))
    (hgg' : range (g' - g) ≤ I ^ (c + 1) • (⊤ : Submodule A N))
    (hI : I ≤ Ring.jacobson A) (hcomplex' : g'.comp f' = 0) :
    Function.Exact f' g' := by
  exact hexact.of_congr_mod_pow_and_artinRees hf hg hff' hgg' hI hcomplex'

end Source
