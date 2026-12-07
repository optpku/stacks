module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Small Extensions of Local Artinian Rings

This leaf owns the deformation-theoretic notion of a small extension as a
property of a commutative ring homomorphism.  The source local-Artinian data,
surjectivity, and length-one kernel are primitive; locality, Artinianness, and
square-zero consequences are exposed separately for downstream lifting
arguments.

@stack 02HS
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring map `φ : B' →+* B` is a small extension when `B'` is a local
Artinian ring, `B` is nontrivial, `φ` is surjective, and `RingHom.ker φ` has length `1` as a
`B'`-module. -/
@[stacks 02HS]
class IsSmallExtension {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    (φ : B' →+* B) : Prop where
  /-- The source of a small extension is local. -/
  [instIsLocalRingSource : IsLocalRing B']
  /-- The source of a small extension is Artinian. -/
  [instIsArtinianRingSource : IsArtinianRing B']
  /-- The target of a small extension is nontrivial. -/
  [instNontrivialTarget : Nontrivial B]
  /-- A small extension is surjective. -/
  surjective : Function.Surjective φ
  /-- The kernel of a small extension has module length one over its source. -/
  ker_length : Module.length B' (RingHom.ker φ) = 1

attribute [instance] IsSmallExtension.instIsLocalRingSource
attribute [instance] IsSmallExtension.instIsArtinianRingSource
attribute [instance] IsSmallExtension.instNontrivialTarget

namespace IsSmallExtension

/-- The source of a small extension is a local ring. -/
theorem isLocalRingSource {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] : IsLocalRing B' := hφ.instIsLocalRingSource

/-- The source of a small extension is an Artinian ring. -/
theorem isArtinianRingSource {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] : IsArtinianRing B' :=
  hφ.instIsArtinianRingSource

/-- The target of a small extension is a local ring. -/
theorem isLocalRingTarget {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] : IsLocalRing B := by
  let e := RingHom.quotientKerEquivOfSurjective hφ.surjective
  have hker : RingHom.ker φ ≠ (⊤ : Ideal B') := by
    intro h
    have : ∀ x : B, x = 0 := by
      intro x
      obtain ⟨y, rfl⟩ := hφ.surjective x
      have hy : y ∈ RingHom.ker φ := by rw [h]; simp
      exact RingHom.mem_ker.mp hy
    exact not_subsingleton B ⟨fun a b => (this a).trans (this b).symm⟩
  letI : Nontrivial (B' ⧸ RingHom.ker φ) := Ideal.Quotient.nontrivial_iff.mpr hker
  letI : IsLocalRing (B' ⧸ RingHom.ker φ) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  exact e.isLocalRing

/-- The target of a small extension is an Artinian ring. -/
theorem isArtinianRingTarget {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] : IsArtinianRing B := by
  letI : IsArtinianRing (B' ⧸ RingHom.ker φ) :=
    (Ideal.Quotient.mk (RingHom.ker φ)).surjective.isArtinianRing
  exact (RingHom.quotientKerEquivOfSurjective hφ.surjective).isArtinianRing

/-- A small extension is a local ring homomorphism. -/
instance instIsLocalHom {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    (φ : B' →+* B) [hφ : φ.IsSmallExtension] : IsLocalHom φ :=
  IsLocalHom.of_surjective φ hφ.surjective

/-- The kernel of a small extension is a simple module over the source. -/
instance instKerIsSimpleModule {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    (φ : B' →+* B) [hφ : φ.IsSmallExtension] : IsSimpleModule B' (RingHom.ker φ) :=
  Module.length_eq_one_iff.mp hφ.ker_length

/-- The kernel of a small extension lies in the source maximal ideal. -/
theorem ker_le_maximalIdeal {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] :
    RingHom.ker φ ≤ IsLocalRing.maximalIdeal B' := by
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal]
  rw [mem_nonunits_iff]
  intro hxunit
  have hzero : IsUnit (φ x) := hxunit.map φ
  rw [RingHom.mem_ker.mp hx] at hzero
  exact not_isUnit_zero hzero

/-- The square of the kernel of a small extension vanishes. -/
theorem ker_sq_eq_bot {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    {φ : B' →+* B} [hφ : φ.IsSmallExtension] : RingHom.ker φ ^ 2 = ⊥ := by
  have hann : Module.annihilator B' (RingHom.ker φ) = IsLocalRing.maximalIdeal B' := by
    exact IsLocalRing.eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal
      (R := B') (M := RingHom.ker φ))
  rw [pow_two]
  apply le_antisymm
  · refine Ideal.mul_le.mpr ?_
    intro x hx y hy
    have hxann : x ∈ Module.annihilator B' (RingHom.ker φ) := by
      rw [hann]
      exact ker_le_maximalIdeal hx
    have hxy := (Submodule.mem_annihilator.mp hxann) y hy
    simpa [smul_eq_mul] using hxy
  · exact bot_le

/-- Every small extension is canonically a square-zero extension. -/
instance instIsSquareZeroExtension {B' : Type u} {B : Type v}
    [CommRing B'] [CommRing B] (phi : B' →+* B) [phi.IsSmallExtension] :
    phi.IsSquareZeroExtension where
  surjective := IsSmallExtension.surjective (φ := phi)
  ker_sq_eq_bot := ker_sq_eq_bot (φ := phi)

/-- The maximal ideal of the source of a small extension is nilpotent. -/
@[stacks 0DYG "small-extension source maximal ideal is nilpotent"]
theorem sourceMaximalIdeal_isNilpotent
    {B' : Type u} {B : Type v} [CommRing B'] [CommRing B]
    (φ : B' →+* B) [hφ : φ.IsSmallExtension] :
    IsNilpotent (IsLocalRing.maximalIdeal B') := by
  letI : IsArtinianRing B' := hφ.instIsArtinianRingSource
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal B']
  simpa only [Ideal.jacobson_bot] using
    (IsArtinianRing.isNilpotent_jacobson_bot (R := B'))

end IsSmallExtension

/-- A surjective map from a local Artinian ring to a nontrivial ring whose kernel has length one
is a small extension. -/
theorem IsSmallExtension.of_surjective_of_ker_length
    {B' : Type u} {B : Type v} [CommRing B'] [CommRing B] (φ : B' →+* B)
    [IsLocalRing B'] [IsArtinianRing B'] [Nontrivial B]
    (h_surjective : Function.Surjective φ)
    (h_ker_length : Module.length B' (RingHom.ker φ) = 1) : φ.IsSmallExtension :=
  { surjective := h_surjective
    ker_length := h_ker_length }

end RingHom
