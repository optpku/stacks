module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.InternalCommRing
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom

/-!
# Cotangent complexes of morphisms of ringed topoi

A geometric morphism and a map from the inverse-image commutative structure sheaf determine
an integer-indexed cochain complex of modules over the source structure sheaf.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalRing
open SheafOfModules.RingedSite

noncomputable section

universe uC uD vC vD w

namespace CategoryTheory.MorphismOfTopoiIn

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget RingCat.{w})]

variable [JC.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
variable [HasWeakSheafify JC CommRingCat.{w}]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{w}]
variable [∀ {R R' : Sheaf JC RingCat.{w}} (α : R ⟶ R'),
  (SheafOfModules.restrictScalars.{w} α).IsRightAdjoint]
variable {OC : Sheaf JC CommRingCat.{w}} {OD : Sheaf JD CommRingCat.{w}}

/-- The cotangent complex of a geometric morphism with structure map `f♯ : f⁻¹ O_D ⟶ O_C`
is the relative cotangent complex `L_{O_C / f⁻¹ O_D}`. -/
def cotangentComplex (f : MorphismOfTopoiIn.{uD, uC, vD, vC, w} JD JC)
    (structureMap : (commRingInverseImage f).obj OD ⟶ OC) :
    CochainComplex (SheafOfModules.{w} (ringSheaf JC OC)) ℤ :=
  CotangentComplex.obj ((commRingInverseImage f).obj OD) (Under.mk structureMap)

/-- The cotangent complex is computed by the relative cotangent construction on the
inverse-image structure-sheaf map. -/
theorem cotangentComplex_eq (f : MorphismOfTopoiIn.{uD, uC, vD, vC, w} JD JC)
    (structureMap : (commRingInverseImage f).obj OD ⟶ OC) :
    cotangentComplex f structureMap =
      CotangentComplex.obj ((commRingInverseImage f).obj OD) (Under.mk structureMap) := by rfl

end CategoryTheory.MorphismOfTopoiIn

namespace RingedSite.ToposHom

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (forget RingCat.{w})]
variable [JD.HasSheafCompose (forget RingCat.{w})]
variable [JC.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
variable [HasWeakSheafify JC CommRingCat.{w}]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{w}]
variable [∀ {R R' : Sheaf JC RingCat.{w}} (α : R ⟶ R'),
  (SheafOfModules.restrictScalars.{w} α).IsRightAdjoint]
variable {OC : Sheaf JC CommRingCat.{w}} {OD : Sheaf JD CommRingCat.{w}}

/-- The commutative structure-sheaf map is the fully faithful lift of the ring-valued
structure map composed with the canonical inverse-image ring comparison. -/
def commRingStructureMap
    (f : ToposHom (RingedSite.ofCommRingSheaf JC OC)
      (RingedSite.ofCommRingSheaf JD OD)) :
    f.toTopos.commRingInverseImage.obj OD ⟶ OC :=
  InternalCommRing.CommRingSheaves.fullyFaithfulForgetRing.preimage
    ((f.toTopos.commRingInverseImageForgetRingIso).hom.app OD ≫ f.structureMap)

/-- Forgetting commutativity recovers the ring-valued structure map composed with the
canonical comparison between commutative-ring and ring inverse image. -/
theorem commRingStructureMap_forget
    (f : ToposHom (RingedSite.ofCommRingSheaf JC OC)
      (RingedSite.ofCommRingSheaf JD OD)) :
    ringSheafOfCommMap (commRingStructureMap f) =
      (f.toTopos.commRingInverseImageForgetRingIso).hom.app OD ≫ f.structureMap := by
  exact InternalCommRing.CommRingSheaves.fullyFaithfulForgetRing.map_preimage _

/-- The cotangent complex of a ringed-topos morphism is the relative cotangent complex of
its commutative inverse-image structure-sheaf map. -/
abbrev commRingCotangentComplex
    (f : ToposHom (RingedSite.ofCommRingSheaf JC OC)
      (RingedSite.ofCommRingSheaf JD OD)) :
    CochainComplex (SheafOfModules.{w} (ringSheaf JC OC)) ℤ :=
  CategoryTheory.MorphismOfTopoiIn.cotangentComplex f.toTopos (commRingStructureMap f)

/-- The cotangent complex of a ringed-topos morphism is computed from its lifted structure
map by the relative cotangent construction. -/
theorem commRingCotangentComplex_eq
    (f : ToposHom (RingedSite.ofCommRingSheaf JC OC)
      (RingedSite.ofCommRingSheaf JD OD)) :
    commRingCotangentComplex f =
      CotangentComplex.obj (f.toTopos.commRingInverseImage.obj OD)
        (Under.mk (commRingStructureMap f)) := by rfl

end RingedSite.ToposHom
