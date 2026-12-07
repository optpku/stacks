module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Iterated Localizations of Modules

This leaf owns the canonical map from a module localized successively at two
submonoids to the localization at their supremum.  It deliberately separates
that concrete map from the proposition that it is an equivalence, so no
unproved localization property is installed as a global instance.

@stack 051T
-/

@[expose] public section

universe u v

namespace LocalizedModule

variable {R : Type u} [CommSemiring R]

/-- Tag `051T`: the canonical map from a module to its localization first at
`T` and then at `S`. -/
@[stacks 051T "iterated localized module map"]
noncomputable def iteratedMkLinearMap
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    M →ₗ[R] LocalizedModule S (LocalizedModule T M) :=
  (LocalizedModule.mkLinearMap S (LocalizedModule T M)).comp
    (LocalizedModule.mkLinearMap T M)

/-- Tag `051T`: the canonical comparison from a module localized first at
`T` and then at `S` to its localization at `S ⊔ T`. -/
@[stacks 051T "iterated localized module comparison"]
noncomputable def iteratedToSup
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    LocalizedModule S (LocalizedModule T M) →ₗ[R] LocalizedModule (S ⊔ T) M :=
  LocalizedModule.lift S
    (LocalizedModule.liftOfLE T (S ⊔ T) (le_sup_right : T ≤ S ⊔ T))
      (fun s ↦ IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (S ⊔ T) M)
      ⟨s.1, (le_sup_left : S ≤ S ⊔ T) s.2⟩)

/-- Tag `051T`: the linear equivalence from an iterated localization to the
localization at the supremum, constructed from an explicitly supplied
bijectivity witness. -/
@[stacks 051T "iterated localized module comparison equivalence"]
noncomputable def iteratedToSupEquiv
    (S T : Submonoid R) {M : Type v} [AddCommMonoid M] [Module R M]
    (h : Function.Bijective (iteratedToSup S T M)) :
    LocalizedModule S (LocalizedModule T M) ≃ₗ[R] LocalizedModule (S ⊔ T) M :=
  LinearEquiv.ofBijective (iteratedToSup S T M) h

/-- The forward linear map of `iteratedToSupEquiv` is the canonical comparison
map from which it is constructed. -/
@[simp, stacks 051T "iterated localized module comparison equivalence map"]
theorem iteratedToSupEquiv_toLinearMap
    (S T : Submonoid R) {M : Type v} [AddCommMonoid M] [Module R M]
    (h : Function.Bijective (iteratedToSup S T M)) :
    (iteratedToSupEquiv S T h).toLinearMap = iteratedToSup S T M := sorry

/-- Applying `iteratedToSupEquiv` agrees with the canonical comparison map. -/
@[simp, stacks 051T "iterated localized module comparison equivalence application"]
theorem iteratedToSupEquiv_apply
    (S T : Submonoid R) {M : Type v} [AddCommMonoid M] [Module R M]
    (h : Function.Bijective (iteratedToSup S T M))
    (x : LocalizedModule S (LocalizedModule T M)) :
    iteratedToSupEquiv S T h x = iteratedToSup S T M x := sorry

/-- Tag `051T`: the iterated canonical localization map has the universal
property of localization at the combined denominator submonoid. -/
@[stacks 051T "iterated localized module property"]
theorem iteratedMk_isLocalizedModule
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    IsLocalizedModule (S ⊔ T) (iteratedMkLinearMap S T M) := by
  have hT (t : T) : IsUnit
      (algebraMap R (Module.End R (LocalizedModule S (LocalizedModule T M))) t) := by
    have ht := (Module.End.isUnit_iff _).mp
      (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap T M) t)
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      induction x using LocalizedModule.induction_on with | _ m s =>
        induction y using LocalizedModule.induction_on with | _ n t' =>
          change (t : R) • LocalizedModule.mk m s =
            (t : R) • LocalizedModule.mk n t' at hxy
          rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
            LocalizedModule.mk_eq] at hxy
          obtain ⟨c, hc⟩ := hxy
          apply LocalizedModule.mk_eq.mpr
          refine ⟨c, ht.injective ?_⟩
          change (t : R) • (c • t' • m) = (t : R) • (c • s • n)
          simpa only [Submonoid.smul_def, smul_comm (t : R)] using hc
    · intro x
      induction x using LocalizedModule.induction_on with | _ m s =>
        obtain ⟨n, hn⟩ := ht.surjective m
        refine ⟨LocalizedModule.mk n s, ?_⟩
        change (t : R) • LocalizedModule.mk n s = LocalizedModule.mk m s
        rw [LocalizedModule.smul'_mk]
        exact congrArg (fun z ↦ LocalizedModule.mk z s) hn
  constructor
  · intro x
    obtain ⟨s, hs, t, ht, hst⟩ := Submonoid.mem_sup.mp x.2
    rw [← hst, map_mul]
    exact (IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap S (LocalizedModule T M)) ⟨s, hs⟩).mul (hT ⟨t, ht⟩)
  · intro y
    obtain ⟨⟨z, s⟩, hs⟩ := IsLocalizedModule.surj S
      (LocalizedModule.mkLinearMap S (LocalizedModule T M)) y
    obtain ⟨⟨m, t⟩, ht⟩ := IsLocalizedModule.surj T
      (LocalizedModule.mkLinearMap T M) z
    refine ⟨⟨m, ⟨s.1 * t.1, Submonoid.mul_mem_sup s.2 t.2⟩⟩, ?_⟩
    change (s.1 * t.1) • y =
      LocalizedModule.mkLinearMap S (LocalizedModule T M)
        (LocalizedModule.mkLinearMap T M m)
    change s.1 • y = LocalizedModule.mkLinearMap S (LocalizedModule T M) z at hs
    change t.1 • z = LocalizedModule.mkLinearMap T M m at ht
    rw [mul_comm s.1 t.1, mul_smul, hs, ← map_smul, ht]
  · intro x y hxy
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq
      (S := S) (f := LocalizedModule.mkLinearMap S (LocalizedModule T M)) hxy
    have hs' : LocalizedModule.mkLinearMap T M (s.1 • x) =
        LocalizedModule.mkLinearMap T M (s.1 • y) := by
      simpa only [Submonoid.smul_def, map_smul] using hs
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := T) hs'
    refine ⟨⟨s.1 * t.1, Submonoid.mul_mem_sup s.2 t.2⟩, ?_⟩
    simpa only [Submonoid.smul_def, mul_smul, smul_comm s.1 t.1] using ht

/-- The comparison to the supremum localization agrees with the canonical
localization map on the original module. -/
@[stacks 051T "iterated localized module comparison composition"]
theorem iteratedToSup_comp
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    (iteratedToSup S T M).comp (iteratedMkLinearMap S T M) =
      LocalizedModule.mkLinearMap (S ⊔ T) M := sorry

/-- The comparison to the supremum localization sends a canonical iterated
image to the corresponding canonical image at `S ⊔ T`. -/
@[simp, stacks 051T "iterated localized module comparison application"]
theorem iteratedToSup_apply_iteratedMk
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] (m : M) :
    iteratedToSup S T M (iteratedMkLinearMap S T M m) =
      LocalizedModule.mkLinearMap (S ⊔ T) M m := sorry

/-- Tag `051T`: the canonical comparison from an iterated localization to the
localization at the supremum is bijective. -/
@[stacks 051T "iterated localized module comparison bijective"]
theorem iteratedToSup_bijective
    (S T : Submonoid R) (M : Type v) [AddCommMonoid M] [Module R M] :
    Function.Bijective (iteratedToSup S T M) := sorry

end LocalizedModule
