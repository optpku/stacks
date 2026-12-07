module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Power maps between roots of unity

The divisibility map `μₙ(R) → μₘ(R)` is obtained by raising a unit to `n / m`.
The map is kept separate from any field- or ramification-specific argument so that tower
comparisons can use it directly.

@stack 0BU7
-/

universe u

namespace rootsOfUnity

variable {R : Type u} [CommMonoid R] {m n k : ℕ}

/-- The powered unit is an `m`th root of unity when `m ∣ n` and the source is an `n`th root. -/
@[stacks 0BU7 "power map membership for roots of unity"]
theorem powMap_mem (h : m ∣ n) (ζ : rootsOfUnity n R) :
    (ζ : Units R) ^ (n / m) ∈ rootsOfUnity m R := sorry

/-- Raising roots of unity to the quotient exponent preserves the identity. -/
@[stacks 0BU7 "power map identity law for roots of unity"]
theorem powMap_one (h : m ∣ n) :
    ((1 : rootsOfUnity n R) : Units R) ^ (n / m) =
      ((1 : rootsOfUnity m R) : Units R) := sorry

/-- Raising roots of unity to the quotient exponent preserves multiplication. -/
@[stacks 0BU7 "power map multiplication law for roots of unity"]
theorem powMap_mul (h : m ∣ n) (ζ ξ : rootsOfUnity n R) :
    ((ζ * ξ : rootsOfUnity n R) : Units R) ^ (n / m) =
      ((ζ : Units R) ^ (n / m)) * ((ξ : Units R) ^ (n / m)) := sorry

/-- The canonical homomorphism `μₙ(R) → μₘ(R)` for a divisibility proof `m ∣ n`. -/
@[stacks 0BU7 "power map on roots of unity",
  stacks 09EE "tame inertia roots-of-unity map"]
def powMap (h : m ∣ n) : rootsOfUnity n R →* rootsOfUnity m R where
  toFun ζ := ⟨(ζ : Units R) ^ (n / m), powMap_mem h ζ⟩
  map_one' := Subtype.ext (powMap_one h)
  map_mul' ζ ξ := Subtype.ext (powMap_mul h ζ ξ)

/-- The underlying unit of `powMap` is the expected power. -/
@[simp, stacks 0BU7 "power map application on roots of unity",
  stacks 09EE "tame inertia roots-of-unity map evaluation"]
theorem powMap_coe_apply (h : m ∣ n) (ζ : rootsOfUnity n R) :
    (powMap h ζ : Units R) = (ζ : Units R) ^ (n / m) := sorry

/-- Power maps compose along a chain of divisibility. -/
@[stacks 0BU7 "composition of roots-of-unity power maps"]
theorem powMap_comp (hmn : m ∣ n) (hnk : n ∣ k) :
    (powMap (R := R) (m := m) (n := n) hmn).comp
        (powMap (R := R) (m := n) (n := k) hnk) =
      powMap (R := R) (m := m) (n := k) (hmn.trans hnk) := sorry

/-- Divisibility transition for the inverse system of roots of unity.
For nonzero target index this is the usual quotient power map. The only arrow
with target index zero is the zero self-arrow, which must act as the identity;
the raw quotient formula would instead use exponent `0 / 0 = 0`. -/
def transitionMap (h : m ∣ n) : rootsOfUnity n R →* rootsOfUnity m R := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 0 := by
      obtain ⟨a, ha⟩ := h
      simpa using ha
    subst n
    exact MonoidHom.id _
  · exact powMap h

/-- Away from zero, the transition is the original quotient power map. -/
theorem transitionMap_of_ne_zero (h : m ∣ n) (hm : m ≠ 0) :
    transitionMap (R := R) h = powMap h := by
  simp [transitionMap, hm]

/-- Self-transitions, including the zero self-transition, are identities. -/
@[simp] theorem transitionMap_self (n : ℕ) :
    transitionMap (R := R) (dvd_refl n) = MonoidHom.id _ := by
  by_cases hn : n = 0
  · subst n
    simp [transitionMap]
  · rw [transitionMap_of_ne_zero _ hn]
    apply MonoidHom.ext
    intro ζ
    apply Subtype.ext
    simp [powMap, Nat.div_self (Nat.pos_of_ne_zero hn)]

/-- The transitions compose along divisibility, also when an index is zero. -/
theorem transitionMap_comp (hmn : m ∣ n) (hnk : n ∣ k) :
    (transitionMap (R := R) hmn).comp (transitionMap hnk) =
      transitionMap (hmn.trans hnk) := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 0 := by
      obtain ⟨a, ha⟩ := hmn
      simpa using ha
    subst n
    have hk : k = 0 := by
      obtain ⟨a, ha⟩ := hnk
      simpa using ha
    subst k
    simp [transitionMap]
  · by_cases hn : n = 0
    · subst n
      have hk : k = 0 := by
        obtain ⟨a, ha⟩ := hnk
        simpa using ha
      subst k
      simp [transitionMap, hm]
    · simp only [transitionMap_of_ne_zero _ hm, transitionMap_of_ne_zero _ hn]
      exact powMap_comp hmn hnk

end rootsOfUnity
