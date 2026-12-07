module

public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.FieldTheory.IsSepClosed.Equiv

@[expose] public section

/-!
# Strict Henselian Local Rings

A local ring is strictly henselian if it is henselian and its residue field is separably
algebraically closed.

## Main definitions

* `StrictHenselianLocalRing` — henselian local ring with separably closed residue field.

## Main results

* Separably closed fields are strictly henselian.
-/

open IsLocalRing

universe u

section

variable (R : Type u) [CommRing R]

/-- A local ring is strictly henselian if it is henselian and its residue field is separably
algebraically closed. -/
@[stacks 04GF "Definition 10.153.1 (2)"]
class StrictHenselianLocalRing : Prop extends HenselianLocalRing R, IsSepClosed (ResidueField R)

/-- Strict henselianity supplies both henselianity and a separably closed residue field. -/
@[stacks 04GF "Definition 10.153.1 (2), strict henselian conditions"]
theorem StrictHenselianLocalRing.spec [StrictHenselianLocalRing R] :
    HenselianLocalRing R ∧ IsSepClosed (ResidueField R) :=
  ⟨inferInstance, inferInstance⟩

variable (K : Type u) [Field K] [IsSepClosed K]

/-- A separably closed field is strictly henselian. -/
instance instStrictHenselianLocalRing : StrictHenselianLocalRing K where
  toHenselianLocalRing := inferInstance
  splits_of_separable p hp := by
    let e := RingEquiv.ofBijective (residue K)
      ⟨(residue K).injective, residue_surjective⟩
    have h := (IsSepClosed.splits_of_separable (p.map e.symm.toRingHom)
      hp.map).map e.toRingHom
    simpa only [Polynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom,
      Polynomial.map_id] using h

end
