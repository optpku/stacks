module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical localized submodule order and images

This leaf records model-free order and image consequences for canonical
submodule localization. It packages the frequent situations where one
localized scalar gives an inclusion or a submodule becomes all of the
localized source module.

The inclusion and top criteria below are general localization consequences used
in [Stacks 00DV](https://stacks.math.columbia.edu/tag/00DV), part (3).

@stack 05N6
-/

@[expose] public section

universe u v w

namespace Submodule

open scoped Pointwise

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]
variable {N : Type w} [AddCommMonoid N] [Module R N]

/- The canonical `localized` API hides the chosen `Localization S` model. -/

/-- A scalar from the localizing submonoid that sends `P` into `Q` gives the corresponding
inclusion after canonical localization. -/
theorem localized_le_localized_of_smul_le
    (S : Submonoid R) {P Q : Submodule R M} (s : S) (h : s • P ≤ Q) :
    P.localized S ≤ Q.localized S :=
  localized'_le_localized'_of_smul_le (Localization S) S
    (LocalizedModule.mkLinearMap S M) s h

/-- If one localized scalar sends the top submodule into `P`, then `P` becomes top after
canonical localization. -/
theorem localized_eq_top_of_smul_top_le
    (S : Submonoid R) (P : Submodule R M) (s : S)
    (h : s • (⊤ : Submodule R M) ≤ P) : P.localized S = ⊤ := by
  apply top_unique
  simpa only [localized, localized'_top] using
    (localized_le_localized_of_smul_le S s h)

/-- The localization of the image of a submodule that becomes
all of the localized source is the range of the localized linear map. -/
@[stacks 05N6 "localized submodule image"]
theorem localized_map_eq_range
    (S : Submonoid R) (f : M →ₗ[R] N) (P : Submodule R M)
    (hP : P.localized S = ⊤) :
    (P.map f).localized S = LinearMap.range (LocalizedModule.map S f) := sorry

end Submodule
