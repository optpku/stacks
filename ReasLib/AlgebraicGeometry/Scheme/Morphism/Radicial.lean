module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Radicial morphisms of schemes

This module names universally injective scheme morphisms as radicial and
exposes their residue-field characterization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A radicial scheme morphism is a universally injective morphism.
By Stacks tags 01S3 and 01S4, this is equivalent to injectivity on points and purely
inseparable residue-field maps; see `radicial_iff`. -/
abbrev Radicial (f : X ⟶ S) : Prop := UniversallyInjective f

/-- A radicial scheme morphism is injective on underlying points. -/
theorem Radicial.injective [h : Radicial f] : Function.Injective f := f.injective

/-- A radicial scheme morphism induces a purely inseparable extension on each residue field. -/
theorem residueField_isPurelyInseparable (x : X) [h : Radicial f] :
    IsPurelyInseparable (S.residueField (f x)) (X.residueField x) := by
  have hκ : Function.Injective f ∧ ∀ x, (f.residueFieldMap x).hom.IsPurelyInseparable :=
    ((tfae_universallyInjective f).out 0 2).mp h
  exact hκ.2 x

/-- A scheme morphism is radicial exactly when it is injective on points and every induced
map of residue fields is purely inseparable. -/
theorem radicial_iff :
    Radicial f ↔ Function.Injective f ∧
      ∀ x, (f.residueFieldMap x).hom.IsPurelyInseparable :=
  (tfae_universallyInjective f).out 0 2

/-- A scheme morphism is radicial exactly when it is universally injective. -/
theorem radicial_iff_universallyInjective : Radicial f ↔ UniversallyInjective f := Iff.rfl

end

end AlgebraicGeometry
