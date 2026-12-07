module

public import Mathlib.CategoryTheory.Core
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.LocalProperties.Exactness
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Invertible modules and rank one

This module connects the categorical notion of a tensor-invertible object in `ModuleCat R` with
Mathlib's `Module.Invertible` predicate and finite local freeness of rank `1`. It also exposes the
dual module as the canonical value of any chosen tensor inverse.

@stack 0B8H
@stack 0B8I
-/

open CategoryTheory MonoidalCategory

universe u v w

namespace Module

namespace Invertible

section RankOne

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- An invertible module is canonically finite locally free of rank `1`. This is the only global
instance direction; the converse remains an explicit constructor to avoid an instance loop. -/
@[stacks 0B8I "invertible modules are finite locally free of rank one"]
instance instFiniteLocallyFreeOfRankOne [Module.Invertible R M] :
    Module.FiniteLocallyFreeOfRank R M 1 := by
  obtain ⟨s, hs, hfree⟩ := exists_finset_free_localization R M
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  letI := hfree f hf
  obtain ⟨e⟩ := (free_iff_linearEquiv
    (R := Localization.Away f) (M := LocalizedModule.Away f M)).mp inferInstance
  exact ⟨e ≪≫ₗ (LinearEquiv.funUnique (Fin 1) (Localization.Away f)
    (Localization.Away f)).symm⟩

-- Keep this proof independent of the admitted self-local-freeness instance in ReasLib.
attribute [-instance] Module.FiniteLocallyFree.instSelf in
/-- A finite locally free module of rank `1` is invertible. -/
@[stacks 0B8I "finite locally free modules of rank one are invertible"]
theorem of_finiteLocallyFreeOfRank_one [Module.FiniteLocallyFreeOfRank R M 1] :
    Module.Invertible R M := by
  obtain ⟨s, hs, hlocal⟩ :=
    FiniteLocallyFreeOfRank.exists_standardOpen_cover (R := R) (M := M) (r := 1)
  letI : Module.FinitePresentation R M := by
    refine Module.FinitePresentation.of_localizationSpan s hs fun f ↦ ?_
    obtain ⟨e⟩ := hlocal f.val f.property
    letI := Module.Free.of_equiv e.symm
    letI := Module.Finite.equiv e.symm
    exact Module.finitePresentation_of_projective _ _
  let A (f : s) := Localization.Away f.val
  let L (f : s) := LocalizedModule.Away f.val M
  let loc (f : s) := LocalizedModule.mkLinearMap (Submonoid.powers f.val) M
  let dualLoc (f : s) := IsLocalizedModule.mapExtendScalars
    (Submonoid.powers f.val) (loc f) (Algebra.linearMap R (A f)) (A f)
  let tensLoc (f : s) := TensorProduct.map (dualLoc f) (loc f)
  refine ⟨bijective_of_isLocalized_span s hs
    (fun f ↦ TensorProduct R (Module.Dual (A f) (L f)) (L f)) tensLoc
    A (fun f ↦ Algebra.linearMap R (A f)) (contractLeft R M) fun f ↦ ?_⟩
  obtain ⟨e⟩ := hlocal f.val f.property
  let e' := e ≪≫ₗ LinearEquiv.funUnique (Fin 1) (A f) (A f)
  letI : Module.Invertible (A f) (L f) := Module.Invertible.congr e'.symm
  let eval : TensorProduct R (Module.Dual (A f) (L f)) (L f) →ₗ[R] A f :=
    ((contractLeft (A f) (L f)).restrictScalars R) ∘ₗ
      (TensorProduct.equivOfCompatibleSMul R (A f) (A f)
        (Module.Dual (A f) (L f)) (L f)).symm.restrictScalars R
  have heval : IsLocalizedModule.map (Submonoid.powers f.val) (tensLoc f)
      (Algebra.linearMap R (A f)) (contractLeft R M) = eval := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers f.val) (tensLoc f)
      (Algebra.linearMap R (A f))
    ext φ m
    change IsLocalizedModule.map (Submonoid.powers f.val) (tensLoc f)
      (Algebra.linearMap R (A f)) (contractLeft R M) ((tensLoc f) (φ ⊗ₜ[R] m)) = _
    rw [IsLocalizedModule.map_apply]
    change algebraMap R (A f) (φ m) =
      (dualLoc f φ) (loc f m)
    exact (IsLocalizedModule.map_apply (Submonoid.powers f.val) (loc f)
      (Algebra.linearMap R (A f)) φ m).symm
  rw [heval]
  exact (Module.Invertible.bijective (R := A f) (M := L f)).comp
    (TensorProduct.equivOfCompatibleSMul R (A f) (A f)
      (Module.Dual (A f) (L f)) (L f)).symm.bijective

/-- Invertibility is equivalent to finite local freeness of rank `1`. -/
@[stacks 0B8I "invertible iff finite locally free of rank one"]
theorem iff_finiteLocallyFreeOfRank_one :
    Module.Invertible R M ↔ Module.FiniteLocallyFreeOfRank R M 1 := by
  exact ⟨fun h ↦ @instFiniteLocallyFreeOfRankOne R _ M _ _ h,
    fun h ↦ @of_finiteLocallyFreeOfRank_one R _ M _ _ h⟩

end RankOne

section TensorInverse

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

/-- A chosen module `N` satisfying `M ⊗[R] N ≃ₗ[R] R` is canonically linearly equivalent to
`Module.Dual R M`. -/
@[stacks 0B8I "Lemma 15.118.2 (2): a tensor inverse is the dual module"]
noncomputable def tensorInverseEquivDual (e : TensorProduct R M N ≃ₗ[R] R) :
    N ≃ₗ[R] Module.Dual R M :=
  Module.Invertible.linearEquivDual (TensorProduct.comm R N M ≪≫ₗ e)

end TensorInverse

end Invertible

end Module

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The categorical tensor-invertibility predicate on `ModuleCat R` agrees with Mathlib's
contraction-map predicate `Module.Invertible`. -/
@[stacks 0B8H "Module-specific form of Definition 15.118.1"]
theorem isInvertibleObject_iff_invertible (M : ModuleCat R) :
    isInvertibleObject M ↔ Module.Invertible R M := sorry
-- Proof strategy: use
-- `MonoidalCategory.isInvertibleObject.iff_exists_rightTensorInverse`.  In the forward direction,
-- turn the categorical isomorphism `M ⊗ N ≅ 𝟙_ (ModuleCat R)` into the corresponding linear
-- equivalence and apply `Module.Invertible.left`.  In the reverse direction, take
-- `Module.Dual R M` as the inverse, compose `TensorProduct.comm` with
-- `Module.Invertible.linearEquiv R M`, convert that linear equivalence to a `ModuleCat` isomorphism,
-- and apply the same one-sided tensor-inverse criterion.

/-- A module is a trivial tensor-invertible object exactly when it is linearly equivalent to the
base ring. -/
@[stacks 0B8H "Trivial-module form of Definition 15.118.1"]
theorem isUnitObject_iff_linearEquiv (M : ModuleCat R) :
    isUnitObject M ↔ Nonempty (M ≃ₗ[R] R) := sorry
-- Proof strategy: unfold `MonoidalCategory.isUnitObject`; the monoidal unit of `ModuleCat R` is
-- the regular module `R`.  Convert in both directions with `ModuleCat.linearEquivIsoModuleIso`
-- (and its underlying-linear-equivalence projection), then package or eliminate `Nonempty`.

/-- The full subcategory of tensor-invertible `R`-modules. -/
@[stacks 0B8H "subcategory of invertible modules"]
abbrev Invertible (R : Type u) [CommRing R] : Type (u + 1) :=
    ObjectProperty.FullSubcategory (isInvertibleObject (C := ModuleCat R))

namespace Invertible

/-- The core groupoid of tensor-invertible `R`-modules. -/
@[stacks 0B8H "core groupoid of invertible modules"]
abbrev Core (R : Type u) [CommRing R] : Type (u + 1) :=
    CategoryTheory.Core (ModuleCat.Invertible R)

/-- Finite local freeness of rank `1`, categorical tensor invertibility, and the existence of a
one-sided tensor inverse are equivalent for an `R`-module. -/
@[stacks 0B8I "Lemma 15.118.2 (1): equivalent criteria for an invertible module"]
theorem tfae (M : ModuleCat R) :
    List.TFAE
      [ Module.FiniteLocallyFreeOfRank R M 1
      , isInvertibleObject M
      , ∃ N : ModuleCat R, Nonempty (M ⊗ N ≅ 𝟙_ (ModuleCat R))
      ] := sorry
-- Proof strategy: prove clause `(1) ↔ (2)` by composing
-- `Module.Invertible.iff_finiteLocallyFreeOfRank_one` with
-- `ModuleCat.isInvertibleObject_iff_invertible`.  Prove clause `(2) ↔ (3)` with the braided
-- monoidal theorem `MonoidalCategory.isInvertibleObject.iff_exists_rightTensorInverse`, then close
-- the three-way equivalence using `List.TFAE`.

end Invertible

end ModuleCat

end
