module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Localization.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection formula for localization of module sheaves

This file specializes the generic projection-formula API to extension from a slice site.  The
comparison morphism is explicit for arbitrary monoidal structures.  Invertibility for the
usual module tensor products is stated separately, with the canonical restriction structure
fixed in its type.  The generic isomorphism interfaces require an invertibility hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w z

namespace SheafOfModules.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section General

variable (R : Sheaf J RingCat.{w}) (U : C)
variable [MonoidalCategory (SheafOfModules.{z} (R.over U))]
variable [MonoidalCategory (SheafOfModules.{z} R)]
variable [(restriction R U : SheafOfModules.{z} R ⥤
  SheafOfModules.{z} (R.over U)).IsRightAdjoint]
variable [(restriction R U : SheafOfModules.{z} R ⥤
  SheafOfModules.{z} (R.over U)).LaxMonoidal]

/-- The canonical oplax-monoidal structure on extension from the slice, transferred from its
lax-monoidal right adjoint.  Reducibility lets typeclass search recover the associated
`Adjunction.IsMonoidal` instance without a local instance pin. -/
@[implicit_reducible]
noncomputable instance lowerShriekOplaxMonoidal :
    (lowerShriek R U : SheafOfModules.{z} (R.over U) ⥤
      SheafOfModules.{z} R).OplaxMonoidal :=
  (lowerShriekRestrictionAdj R U).leftAdjointOplaxMonoidal

/-- The canonical localization projection-formula morphism
`jₗ! (G ⊗ j⁻¹ F) ⟶ jₗ! G ⊗ F`. -/
@[stacks 0E8I "comparison"]
noncomputable abbrev projectionFormulaMap
    (G : SheafOfModules.{z} (R.over U)) (F : SheafOfModules.{z} R) :
    (lowerShriek R U).obj (G ⊗ (restriction R U).obj F) ⟶
      (lowerShriek R U).obj G ⊗ F :=
  (lowerShriekRestrictionAdj R U).projectionFormulaMap G F

/-- The localization projection formula in the source orientation
`jₗ! G ⊗ F ≅ jₗ! (G ⊗ j⁻¹ F)`, assuming this comparison is invertible. -/
@[stacks 0E8I "isomorphism"]
noncomputable abbrev projectionFormulaIso
    (G : SheafOfModules.{z} (R.over U)) (F : SheafOfModules.{z} R)
    [IsIso (projectionFormulaMap R U G F)] :
    (lowerShriek R U).obj G ⊗ F ≅
      (lowerShriek R U).obj (G ⊗ (restriction R U).obj F) :=
  (lowerShriekRestrictionAdj R U).projectionFormulaMapIso G F

/-- The unit specialization of the localization projection formula,
`jₗ! (j⁻¹ F) ≅ jₗ! (𝟙_) ⊗ F`. -/
noncomputable abbrev unitProjectionFormulaIso
    (F : SheafOfModules.{z} R)
    [IsIso (projectionFormulaMap R U (𝟙_ _) F)] :
    (lowerShriek R U).obj ((restriction R U).obj F) ≅
      (lowerShriek R U).obj (𝟙_ _) ⊗ F :=
  ((projectionFormulaIso R U (𝟙_ _) F) ≪≫
    (lowerShriek R U).mapIso (λ_ ((restriction R U).obj F))).symm

end General

section Canonical

open SheafOfModules.RingedSite

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]

/-- Extension from a slice site satisfies the projection formula for the canonical module
tensor products and the canonical monoidal restriction functor.

This is a named proposition rather than an instance: the deferred proof must not supply
inverse morphism data through typeclass search. -/
@[stacks 0E8I]
theorem lowerShriekProjectionFormula
    (O : Sheaf J CommRingCat.{w}) (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(restriction (ringSheaf J O) U : SheafOfModules.{w} (ringSheaf J O) ⥤
      SheafOfModules.{w} ((ringSheaf J O).over U)).IsRightAdjoint] :
    letI : (restriction (ringSheaf J O) U : SheafOfModules.{w} (ringSheaf J O) ⥤
      SheafOfModules.{w} ((ringSheaf J O).over U)).LaxMonoidal :=
      (SheafOfModules.RingedSite.Localization.restrictionMonoidal O U).toLaxMonoidal
    (lowerShriekRestrictionAdj (ringSheaf J O) U).ProjectionFormulaMap := sorry

end Canonical

end SheafOfModules.Localization
