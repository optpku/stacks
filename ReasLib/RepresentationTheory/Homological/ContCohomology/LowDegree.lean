module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Continuous one-cocycles of discrete modules

For an arbitrary topological group, use locally constant maps into the coefficient module.
No topology on the coefficient ring, compactness, or finite generation is required.
The quotient here is a cocycle model; its comparison with derived invariants is separate.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat.ContinuousH1

variable {R : Type u} {G : Type v} [CommRing R] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- The module of locally constant crossed homomorphisms. -/
def cocycles (M : DiscreteModuleCat R G) : Submodule R (LocallyConstant G M.obj.V) where
  carrier := {c | ∀ g h, c (g * h) = c g + (M.obj.ρ g).hom (c h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro c d hc hd g h
    change c (g * h) + d (g * h) = _
    rw [hc, hd]
    simp only [LocallyConstant.add_apply, map_add]
    abel
  smul_mem' := by
    intro a c hc g h
    change a • c (g * h) = a • c g + (M.obj.ρ g).hom (a • c h)
    rw [hc, smul_add, map_smul]

/-- A cocycle vanishes at the identity. -/
theorem cocycle_one (M : DiscreteModuleCat R G) (c : cocycles M) : c.val 1 = 0 := by
  have h := c.property 1 1
  simpa using h

/-- Orbit maps of a discrete continuous module are locally constant. -/
theorem orbit_locallyConstant (M : DiscreteModuleCat R G) (m : M.obj.V) :
    IsLocallyConstant (fun g : G ↦ (M.obj.ρ g).hom m) := by
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro g
  have h := (M.property m).preimage
    (continuous_const.mul continuous_id : Continuous (fun h : G ↦ g⁻¹ * h))
  convert h using 1
  ext h
  change h • m = g • m ↔ (g⁻¹ * h) • m = m
  rw [mul_smul, inv_smul_eq_iff]

/-- The coboundary of `m` is the locally constant cocycle `g ↦ g m - m`. -/
def coboundary (M : DiscreteModuleCat R G) : M.obj.V →ₗ[R] cocycles M where
  toFun m := ⟨⟨fun g ↦ (M.obj.ρ g).hom m - m,
    (orbit_locallyConstant M m).sub (IsLocallyConstant.const m)⟩, by
      intro g h
      change (M.obj.ρ (g * h)).hom m - m =
        ((M.obj.ρ g).hom m - m) + (M.obj.ρ g).hom ((M.obj.ρ h).hom m - m)
      rw [M.obj.ρ.map_mul]
      simp only [End.mul_def, ModuleCat.hom_comp, LinearMap.comp_apply, map_sub]
      abel⟩
  map_add' m n := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro g
    change (M.obj.ρ g).hom (m + n) - (m + n) = _
    simp [map_add, add_sub_add_comm]
  map_smul' a m := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro g
    change (M.obj.ρ g).hom (a • m) - a • m = a • ((M.obj.ρ g).hom m - m)
    rw [map_smul, smul_sub]

/-- Continuous one-coboundaries, as a submodule of continuous one-cocycles. -/
def coboundaries (M : DiscreteModuleCat R G) : Submodule R (cocycles M) :=
  LinearMap.range (coboundary M)

/-- Continuous one-cocycles modulo continuous one-coboundaries. -/
abbrev Quotient (M : DiscreteModuleCat R G) := cocycles M ⧸ coboundaries M

/-- The canonical cocycle class map. -/
def classMap (M : DiscreteModuleCat R G) : cocycles M →ₗ[R] Quotient M :=
  (coboundaries M).mkQ

/-- Equality of classes means that the difference is a coboundary. -/
theorem classMap_eq_iff (M : DiscreteModuleCat R G) (c d : cocycles M) :
    classMap M c = classMap M d ↔ ∃ m, coboundary M m = c - d := by
  exact Submodule.Quotient.eq _

/-- Every quotient class has a cocycle representative; this is a proposition, not a
choice of representatives used to define a map. -/
theorem classMap_surjective (M : DiscreteModuleCat R G) :
    Function.Surjective (classMap M) := (coboundaries M).mkQ_surjective

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat.ContinuousH1
