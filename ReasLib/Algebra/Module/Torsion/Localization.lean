module

public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.Finite
public import ReasLib.Algebra.Module.Torsion.Stability

@[expose] public section

/-!
# Torsion stabilization after localization

This file isolates the reusable module-theoretic content of Ogoma's lemma.
Only the localized obstruction quotient needs to be finite. Noetherian modules,
and hence finite modules over Noetherian rings, are special cases.
-/

universe u v

namespace Submodule

variable (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]

/-- The inverse image of the localized `π²`-torsion, not just the ordinary
`π²`-torsion in `M`. -/
noncomputable abbrev localizedTorsionPreimage (S : Submonoid A) (π : A) : Submodule A M :=
  (torsionBy A (LocalizedModule S M) (π ^ 2)).comap
    (LocalizedModule.mkLinearMap S M)

/-- Ogoma's obstruction quotient `K'/K`, where `K = M[π]` and `K'` is the
inverse image of localized `π²`-torsion. Ordinary `TorsionStep` does not suffice. -/
abbrev LocalizedTorsionObstruction (S : Submonoid A) (π : A) : Type v :=
  localizedTorsionPreimage A M S π ⧸
    (torsionBy A M π).comap (localizedTorsionPreimage A M S π).subtype

end Submodule

namespace Module.IsTorsionStable

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]

/-- The algebraic part of Ogoma's argument: any denominator carrying `K'`
into `K` stabilizes torsion after every positive power. -/
theorem of_smul_localizedTorsionPreimage_le (S : Submonoid A) (π : A) (s : S)
    (hs : ∀ x ∈ Submodule.localizedTorsionPreimage A M S π,
      (s : A) • x ∈ Submodule.torsionBy A M π) (n : ℕ+) :
    IsTorsionStable A M (((s : A) ^ (n : ℕ)) * π) := by
  apply le_antisymm (Submodule.torsionBy_le_square _ _ _)
  intro x hx
  have hx' : (π ^ 2) • LocalizedModule.mkLinearMap S M x = 0 := by
    apply LocalizedModule.eq_zero_of_smul_eq_zero
      ((s : A) ^ ((n : ℕ) + (n : ℕ))) (S.pow_mem s.property _) _
    have hscalar : (s : A) ^ ((n : ℕ) + (n : ℕ)) * π ^ 2 =
        ((s : A) ^ (n : ℕ) * π) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_two]
    rw [← mul_smul, hscalar, ← map_smul]
    exact congrArg (LocalizedModule.mkLinearMap S M)
      ((Submodule.mem_torsionBy_iff _ _).mp hx) |>.trans (map_zero _)
  have hkill := (Submodule.mem_torsionBy_iff _ _).mp (hs x hx')
  apply (Submodule.mem_torsionBy_iff _ _).mpr
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt n.pos)
  rw [hk, pow_succ, mul_assoc, mul_smul, mul_smul]
  rw [smul_comm π (s : A)] at hkill
  rw [hkill, smul_zero]

/-- Finite generation is needed only for the localized obstruction `K'/K`.
No finiteness or Noetherian assumption on the ambient module is required. -/
theorem exists_denominator_of_finite_obstruction (S : Submonoid A) (π : A)
    [Module.Finite A (Submodule.LocalizedTorsionObstruction A M S π)]
    (hlocal : IsTorsionStable (Localization S) (LocalizedModule S M)
      (algebraMap A (Localization S) π)) :
    ∃ s : S, ∀ n : ℕ+,
      IsTorsionStable A M (((s : A) ^ (n : ℕ)) * π) := by
  let P := Submodule.localizedTorsionPreimage A M S π
  let Q := (Submodule.torsionBy A M π).comap P.subtype
  let g : (P ⧸ Q) →ₗ[A] M := Q.liftQ (π • P.subtype) (by
    intro x hx
    exact (Submodule.mem_torsionBy_iff _ _).mp hx)
  have hzero : (LocalizedModule.mkLinearMap S M).comp g = 0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Q.mkQ_surjective x
    change LocalizedModule.mkLinearMap S M (π • (x : M)) = 0
    rw [map_smul]
    have hx : LocalizedModule.mkLinearMap S M (x : M) ∈
        Submodule.torsionBy (Localization S) (LocalizedModule S M)
          ((algebraMap A (Localization S) π) ^ 2) := by
      have hx := x.property
      change (π ^ 2) • LocalizedModule.mkLinearMap S M (x : M) = 0 at hx
      simpa only [Submodule.mem_torsionBy_iff, ← map_pow, algebraMap_smul] using hx
    rw [← hlocal] at hx
    simpa only [Submodule.mem_torsionBy_iff, algebraMap_smul] using hx
  obtain ⟨s, hs⟩ := Module.Finite.exists_smul_eq_zero_of_localization
    S (LocalizedModule.mkLinearMap S M) g hzero
  refine ⟨s, fun n => of_smul_localizedTorsionPreimage_le S π s ?_ n⟩
  intro x hx
  apply (Submodule.mem_torsionBy_iff _ _).mpr
  have heq := DFunLike.congr_fun hs (Q.mkQ ⟨x, hx⟩)
  change (s : A) • (π • x) = 0 at heq
  rwa [smul_comm] at heq

/-- Lemma 16.10.1 (Ogoma) (Tag 07FC): if localization makes the torsion
submodules for `π` and `π ^ 2` equal, one denominator makes the corresponding
equality hold globally after every positive power of that denominator. -/
@[stacks 07FC]
theorem exists_denominator [IsNoetherian A M] (S : Submonoid A) (π : A)
    (hlocal : IsTorsionStable (Localization S) (LocalizedModule S M)
      (algebraMap A (Localization S) π)) :
    ∃ s : S, ∀ n : ℕ+,
      IsTorsionStable A M (((s : A) ^ (n : ℕ)) * π) :=
  exists_denominator_of_finite_obstruction S π hlocal

end Module.IsTorsionStable
