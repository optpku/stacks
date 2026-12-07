module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Localization.FractionRing
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Minimal models of curves over discrete valuation rings

This module records minimal models of smooth projective curves with constant global functions.
The curve is the canonical generic fibre over `FractionRing R`; a marking by a separately given
curve is additional model data, rather than part of this morphism property.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A minimal model is flat, of finite type, proper and regular, with no exceptional curve of
the first kind, and with smooth projective curve generic fibre having only constant functions.

We use the actual pullback over the canonical fraction field as the curve, so its generic-fibre
identification is the identity. In particular, this property cannot hold for a morphism with
zero-dimensional generic fibre. A marking by another curve can be supplied separately.
See Stacks, Definition 55.8.4 (tag `0C2V`), and the model convention in Section 55.8. -/
class IsMinimalModel {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) : Prop where
  /-- The canonical generic fibre is a smooth projective curve with `H⁰(C, O_C) = K`.
  Bijectivity refers to the structural constants map, not an arbitrary ring isomorphism. -/
  genericFiber :
    let C := Over.mk (CategoryTheory.Limits.pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))
    Curve C ∧ Smooth C.hom ∧ Projective C.hom ∧
      Function.Bijective (globalSectionsMap C.hom)
  /-- A minimal model is flat over the discrete valuation ring. -/
  flat : Flat f
  /-- A minimal model is of finite type over the discrete valuation ring. -/
  finiteType : FiniteType f
  /-- A minimal model is proper over the discrete valuation ring. -/
  proper : IsProper f
  /-- The source scheme of a minimal model is regular. -/
  regular : Scheme.Regular X
  /-- The source contains no exceptional curve of the first kind. -/
  noExceptionalCurve : ∀ E : X.IdealSheafData, ¬ IsExceptionalCurveFirstKind E

namespace IsMinimalModel

/-- A minimal model morphism is flat. -/
instance instFlat {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsMinimalModel f] : Flat f :=
  IsMinimalModel.flat

/-- A minimal model morphism is of finite type. -/
instance instFiniteType {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsMinimalModel f] : FiniteType f :=
  IsMinimalModel.finiteType

/-- A minimal model morphism is proper. -/
instance instIsProper {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsMinimalModel f] : IsProper f :=
  IsMinimalModel.proper

/-- The defining properties carried by a minimal model morphism. -/
theorem spec {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsMinimalModel f] :
    Flat f ∧ FiniteType f ∧ IsProper f ∧ Scheme.Regular X ∧
      ∀ E : X.IdealSheafData, ¬ IsExceptionalCurveFirstKind E :=
  ⟨IsMinimalModel.flat, IsMinimalModel.finiteType, IsMinimalModel.proper,
    IsMinimalModel.regular f, IsMinimalModel.noExceptionalCurve f⟩

end IsMinimalModel

end AlgebraicGeometry.Scheme.Hom
