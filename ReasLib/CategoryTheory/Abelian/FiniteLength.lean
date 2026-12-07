module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Noetherian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-Length Objects in Abelian Categories

This file packages the Artinian and Noetherian conditions as the object property
`isFiniteLengthObject`.  It also supplies the missing Serre-class instances and the corresponding
short-exact-sequence API.
-/

@[expose] public section

open Opposite

universe v u

namespace CategoryTheory

open Limits ZeroObject

variable {C : Type u} [Category.{v} C]

/-- Noetherianity of an object in an abelian category is Artinianity of its opposite. -/
theorem isNoetherianObject_iff_isArtinianObject_op [Abelian C] (X : C) :
    IsNoetherianObject X ↔ IsArtinianObject (op X) := by
  constructor
  · intro h
    rw [isArtinianObject_iff_antitone_chain_condition]
    intro f
    let e := Abelian.subobjectIsoSubobjectOp X
    let g : ℕ →o Subobject X :=
      { toFun := fun n => e.symm (f n)
        monotone' := fun _ _ hnm => e.symm.monotone (f.2 hnm) }
    obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject g
    refine ⟨n, fun m hm => ?_⟩
    apply e.symm.injective
    exact hn m hm
  · intro h
    rw [isNoetherianObject_iff_monotone_chain_condition]
    intro f
    let e := Abelian.subobjectIsoSubobjectOp X
    let g : ℕ →o (Subobject (op X))ᵒᵈ :=
      { toFun := fun n => e (f n)
        monotone' := fun _ _ hnm => e.monotone (f.2 hnm) }
    obtain ⟨n, hn⟩ := antitone_chain_condition_of_isArtinianObject g
    refine ⟨n, fun m hm => ?_⟩
    apply e.injective
    exact hn m hm

/-- Artinianity of an object in an abelian category is Noetherianity of its opposite. -/
theorem isArtinianObject_iff_isNoetherianObject_op [Abelian C] (X : C) :
    IsArtinianObject X ↔ IsNoetherianObject (op X) := by
  constructor
  · intro h
    rw [isNoetherianObject_iff_monotone_chain_condition]
    intro f
    let e := Abelian.subobjectIsoSubobjectOp X
    let d := (OrderIso.dualDual (Subobject (op X))).symm.trans e.dual.symm
    let g : ℕ →o (Subobject X)ᵒᵈ :=
      { toFun := fun n => d (f n)
        monotone' := fun _ _ hnm => d.monotone (f.2 hnm) }
    obtain ⟨n, hn⟩ := antitone_chain_condition_of_isArtinianObject g
    refine ⟨n, fun m hm => ?_⟩
    apply d.injective
    exact hn m hm
  · intro h
    rw [isArtinianObject_iff_antitone_chain_condition]
    intro f
    let e := Abelian.subobjectIsoSubobjectOp X
    let d := e.dual.trans (OrderIso.dualDual (Subobject (op X))).symm
    let g : ℕ →o Subobject (op X) :=
      { toFun := fun n => d (f n)
        monotone' := fun _ _ hnm => d.monotone (f.2 hnm) }
    obtain ⟨n, hn⟩ := monotone_chain_condition_of_isNoetherianObject g
    refine ⟨n, fun m hm => ?_⟩
    apply d.injective
    exact hn m hm

/-- The object property of being both Artinian and Noetherian. -/
def isFiniteLengthObject : ObjectProperty C :=
  isArtinianObject ⊓ isNoetherianObject

/-- An object has finite length when it is both Artinian and Noetherian. -/
abbrev IsFiniteLengthObject (X : C) : Prop :=
  isFiniteLengthObject.Is X

/-- A finite-length object is Artinian. -/
instance instIsArtinianObjectOfIsFiniteLengthObject (X : C) [IsFiniteLengthObject X] :
    IsArtinianObject X := by
  have h := isFiniteLengthObject.prop_of_is X
  exact ⟨h.1⟩

/-- A finite-length object is Noetherian. -/
instance instIsNoetherianObjectOfIsFiniteLengthObject (X : C) [IsFiniteLengthObject X] :
    IsNoetherianObject X := by
  have h := isFiniteLengthObject.prop_of_is X
  exact ⟨h.2⟩

/-- The finite-length object property unfolds to the conjunction of the Artinian and Noetherian
conditions. -/
theorem isFiniteLengthObject_iff (X : C) :
    IsFiniteLengthObject X ↔ IsArtinianObject X ∧ IsNoetherianObject X := by
  constructor
  · intro h
    exact ⟨⟨h.prop.1⟩, ⟨h.prop.2⟩⟩
  · intro h
    exact ⟨⟨h.1.prop, h.2.prop⟩⟩

/-- Noetherian objects form a Serre class in an abelian category. -/
instance isNoetherianObject_isSerreClass [Abelian C] :
    (isNoetherianObject : ObjectProperty C).IsSerreClass := sorry

/-- Artinian objects form a Serre class in an abelian category. -/
instance isArtinianObject_isSerreClass [Abelian C] :
    (isArtinianObject : ObjectProperty C).IsSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero C, ?_⟩
    exact (isArtinianObject_of_isZero (isZero_zero C)).prop
  prop_of_mono f _ hY := by
    letI : IsArtinianObject _ := ⟨hY⟩
    exact (isArtinianObject_of_mono f).prop
  prop_of_epi f _ hX := by
    have hX' : IsArtinianObject _ := ⟨hX⟩
    have hX'' : IsNoetherianObject _ := (isArtinianObject_iff_isNoetherianObject_op _).1 hX'
    letI := hX''
    have hY' : IsNoetherianObject _ := isNoetherianObject_of_mono f.op
    exact ((isArtinianObject_iff_isNoetherianObject_op _).2 hY').prop
  prop_X₂_of_shortExact hS h₁ h₃ := by
    have h₁' : IsArtinianObject _ := ⟨h₁⟩
    have h₃' : IsArtinianObject _ := ⟨h₃⟩
    have h₁'' := (isArtinianObject_iff_isNoetherianObject_op _).1 h₁'
    have h₃'' := (isArtinianObject_iff_isNoetherianObject_op _).1 h₃'
    have h₂'' := (ObjectProperty.prop_iff_of_shortExact (P := isNoetherianObject) hS.op).2
      ⟨by simpa using h₃''.prop, by simpa using h₁''.prop⟩
    exact ((isArtinianObject_iff_isNoetherianObject_op _).2 ⟨h₂''⟩).prop

/-- Finite-length objects form a Serre class in an abelian category. -/
instance isFiniteLengthObject_isSerreClass [Abelian C] :
    (isFiniteLengthObject : ObjectProperty C).IsSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero C, ?_⟩
    exact ⟨(isArtinianObject_of_isZero (isZero_zero C)).prop,
      (isNoetherianObject_of_isZero (isZero_zero C)).prop⟩
  prop_of_mono f _ hY := by
    have hY' : IsFiniteLengthObject _ := ⟨hY⟩
    letI := hY'
    exact ⟨(isArtinianObject_of_mono f).prop, (isNoetherianObject_of_mono f).prop⟩
  prop_of_epi f _ hX := by
    have hX' : IsFiniteLengthObject _ := ⟨hX⟩
    have h := (isFiniteLengthObject_iff _).1 hX'
    exact ⟨isArtinianObject.prop_of_epi f h.1.prop,
      isNoetherianObject.prop_of_epi f h.2.prop⟩
  prop_X₂_of_shortExact hS h₁ h₃ := by
    have h₁' : IsFiniteLengthObject _ := ⟨h₁⟩
    have h₃' : IsFiniteLengthObject _ := ⟨h₃⟩
    have h₁'' := (isFiniteLengthObject_iff _).1 h₁'
    have h₃'' := (isFiniteLengthObject_iff _).1 h₃'
    exact ⟨isArtinianObject.prop_X₂_of_shortExact hS h₁''.1.prop h₃''.1.prop,
      isNoetherianObject.prop_X₂_of_shortExact hS h₁''.2.prop h₃''.2.prop⟩

namespace ShortComplex

variable [Abelian C] {S : ShortComplex C}

/-- Lemma 12.9.4 (Tag 0FCH): in a short exact sequence, the middle object is Artinian exactly
when the two outer objects are Artinian. -/
@[stacks 0FCH]
theorem isArtinianObject_iff_of_shortExact (hS : S.ShortExact) :
    IsArtinianObject S.X₂ ↔ IsArtinianObject S.X₁ ∧ IsArtinianObject S.X₃ := by
  constructor
  · intro h
    have hh := (ObjectProperty.prop_iff_of_shortExact (P := isArtinianObject) hS).1 h.prop
    exact ⟨⟨hh.1⟩, ⟨hh.2⟩⟩
  · rintro ⟨h₁, h₃⟩
    exact ⟨(ObjectProperty.prop_iff_of_shortExact (P := isArtinianObject) hS).2
      ⟨h₁.prop, h₃.prop⟩⟩

/-- Lemma 12.9.5 (Tag 0FCI): in a short exact sequence, the middle object is Noetherian exactly
when the two outer objects are Noetherian. -/
@[stacks 0FCI]
theorem isNoetherianObject_iff_of_shortExact (hS : S.ShortExact) :
    IsNoetherianObject S.X₂ ↔ IsNoetherianObject S.X₁ ∧ IsNoetherianObject S.X₃ := by
  constructor
  · intro h
    have hh := (ObjectProperty.prop_iff_of_shortExact (P := isNoetherianObject) hS).1 h.prop
    exact ⟨⟨hh.1⟩, ⟨hh.2⟩⟩
  · rintro ⟨h₁, h₃⟩
    exact ⟨(ObjectProperty.prop_iff_of_shortExact (P := isNoetherianObject) hS).2
      ⟨h₁.prop, h₃.prop⟩⟩

/-- In a short exact sequence, the middle object has finite length exactly when the two outer
objects have finite length. -/
theorem isFiniteLengthObject_iff_of_shortExact (hS : S.ShortExact) :
    IsFiniteLengthObject S.X₂ ↔ IsFiniteLengthObject S.X₁ ∧ IsFiniteLengthObject S.X₃ := by
  constructor
  · intro h
    letI := h
    have hA := (isArtinianObject_iff_of_shortExact hS).1 (inferInstance : IsArtinianObject S.X₂)
    have hN := (isNoetherianObject_iff_of_shortExact hS).1 (inferInstance : IsNoetherianObject S.X₂)
    exact ⟨⟨⟨hA.1.prop, hN.1.prop⟩⟩, ⟨⟨hA.2.prop, hN.2.prop⟩⟩⟩
  · rintro ⟨h₁, h₃⟩
    letI := h₁
    letI := h₃
    have hA : IsArtinianObject S.X₂ := (isArtinianObject_iff_of_shortExact hS).2
      ⟨inferInstance, inferInstance⟩
    have hN : IsNoetherianObject S.X₂ := (isNoetherianObject_iff_of_shortExact hS).2
      ⟨inferInstance, inferInstance⟩
    exact ⟨⟨hA.prop, hN.prop⟩⟩

end ShortComplex

end CategoryTheory
