module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.ComparisonPullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.Conormal

/-!
# Conormal transitivity for formally unramified morphisms

The canonical conormal transitivity sequence of two composable formally unramified scheme
morphisms is exact through its terminal zero.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal.Transitivity

variable {X Y Z : Scheme.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology Z) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology Z) CommRingCat.{u}]
variable [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [(Opens.grothendieckTopology Z).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasBinaryCoproducts
  (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology Y) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology Y) CommRingCat.{u}]
variable [(Opens.grothendieckTopology Y).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [(Opens.grothendieckTopology Y).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasBinaryCoproducts
  (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u})]

namespace UniversalConormal

open AlgebraicGeometry.Thickening.IsUniversalFirstOrder

variable {X : Scheme.{u}} (T U : Thickening.Over X)
  [Thickening.IsUniversalFirstOrder T] [Thickening.IsUniversalFirstOrder U]
  (i : T.left.left ⟶ U.left.left) (hi : i ≫ U.left.hom = T.left.hom)
  [FormallyUnramified T.left.hom] [FormallyUnramified U.left.hom]
  [FormallyUnramified i]

local instance comparisonPullback_formallyUnramified :
    FormallyUnramified (comparisonPullback T U i hi).left.hom := by
  change FormallyUnramified i
  infer_instance

/-- The map induced by the canonical ambient comparison of universal thickenings. -/
noncomputable def baseChange :
    (Scheme.Modules.pullback i).obj (AlgebraicGeometry.Thickening.IsUniversalFirstOrder.conormalSheaf U) ⟶ AlgebraicGeometry.Thickening.IsUniversalFirstOrder.conormalSheaf T :=
  Scheme.Hom.Conormal.map
    (f := i) (i := T.hom.left) (i' := U.hom.left)
    (g := ambientComparison T U i hi) ⟨ambientComparison_comm T U i hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- The map induced by the second projection of the comparison pullback. -/
noncomputable def projection :
    AlgebraicGeometry.Thickening.IsUniversalFirstOrder.conormalSheaf T ⟶ AlgebraicGeometry.Thickening.IsUniversalFirstOrder.conormalSheaf (comparisonPullback T U i hi) :=
  (Scheme.Modules.pullbackId T.left.left).inv.app _ ≫
    Scheme.Hom.Conormal.map
      (f := 𝟙 T.left.left) (i := (comparisonPullback T U i hi).hom.left)
      (i' := T.hom.left)
      (g := pullback.snd U.hom.left (ambientComparison T U i hi))
      ⟨by
        simp only [Category.id_comp]
        change T.hom.left = comparisonPullbackHom T U i hi ≫ _
        exact (comparisonPullbackHom_snd T U i hi).symm⟩

/-- The two canonical universal conormal maps have zero composite. -/
theorem baseChange_comp_projection :
    baseChange T U i hi ≫ projection T U i hi = 0 := sorry

/-- The universal conormal transitivity complex of Stacks 06AE. -/
noncomputable def complex : ShortComplex T.left.left.Modules :=
  ShortComplex.mk (baseChange T U i hi) (projection T U i hi)
    (baseChange_comp_projection T U i hi)

section Immersion

variable [IsImmersion i] [IsImmersion U.left.hom] [IsImmersion T.left.hom]

local instance comparisonPullback_isImmersion :
    IsImmersion (comparisonPullback T U i hi).left.hom := by
  change IsImmersion i
  infer_instance

/-- The middle comparison transported along the prescribed equation over X. -/
noncomputable def immersionMiddleIso :
    Scheme.Hom.conormalSheaf (i ≫ U.left.hom) ≅ AlgebraicGeometry.Thickening.IsUniversalFirstOrder.conormalSheaf T :=
  eqToIso (congrArg Scheme.Hom.conormalSheaf hi) ≪≫ immersionIso T

/-- Compatibility of the first arrow with the three specified immersion comparisons. -/
theorem immersion_baseChange_comm :
    Transitivity.baseChange i U.left.hom ≫ (immersionMiddleIso T U i hi).hom =
      (Scheme.Modules.pullback i).map (immersionIso U).hom ≫ baseChange T U i hi := sorry

/-- Compatibility of the second arrow with the specified immersion comparisons. -/
theorem immersion_projection_comm :
    Transitivity.projection i U.left.hom ≫
        (immersionIso (comparisonPullback T U i hi)).hom =
      (immersionMiddleIso T U i hi).hom ≫ projection T U i hi := sorry

/-- The immersion and universal conormal complexes agree by the canonical comparisons. -/
noncomputable def immersionComplexIso
    [HasBinaryCoproducts
      (CategoryTheory.Sheaf (Opens.grothendieckTopology T.left.left) CommRingCat.{u})]
    [HasBinaryCoproducts
      (CategoryTheory.Sheaf (Opens.grothendieckTopology U.left.left) CommRingCat.{u})] :
    Transitivity.complex i U.left.hom ≅ complex T U i hi :=
  ShortComplex.isoMk
    ((Scheme.Modules.pullback i).mapIso (immersionIso U))
    (immersionMiddleIso T U i hi) (immersionIso (comparisonPullback T U i hi))
    (immersion_baseChange_comm T U i hi).symm (immersion_projection_comm T U i hi).symm

end Immersion
end UniversalConormal

variable {X : Scheme.{u}} (T U : Thickening.Over X)
  [Thickening.IsUniversalFirstOrder T] [Thickening.IsUniversalFirstOrder U]
  (i : T.left.left ⟶ U.left.left) (hi : i ≫ U.left.hom = T.left.hom)

/-- Exactness of the universal conormal transitivity sequence (Stacks 06AE). -/
theorem exact_of_formallyUnramified
    [FormallyUnramified T.left.hom] [FormallyUnramified U.left.hom]
    [FormallyUnramified i] : (UniversalConormal.complex T U i hi).Exact := sorry

/-- The universal conormal projection is an epimorphism. -/
instance projection_epi_of_formallyUnramified
    [FormallyUnramified T.left.hom] [FormallyUnramified U.left.hom]
    [FormallyUnramified i] : Epi (UniversalConormal.projection T U i hi) := sorry

/-- The canonical universal conormal sequence is exact through its terminal zero. -/
theorem exact_and_epi_of_formallyUnramified
    [FormallyUnramified T.left.hom] [FormallyUnramified U.left.hom]
    [FormallyUnramified i] :
    (UniversalConormal.complex T U i hi).Exact ∧
      Epi (UniversalConormal.projection T U i hi) :=
  ⟨exact_of_formallyUnramified T U i hi, projection_epi_of_formallyUnramified T U i hi⟩

end AlgebraicGeometry.Scheme.Hom.Conormal.Transitivity
