module

public import ReasLib.Algebra.Category.Ring.Sheaf.Point
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Points and stalk maps of commutative ringed sites

This file owns the image of a site point under a morphism of commutative ringed sites and the
induced map on commutative stalk rings.  These constructions are independent of module pullback.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

universe uA vA

namespace CategoryTheory.GrothendieckTopology.Point
open Limits Opposite

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (p : Point.{w} K) (F : C ⥤ D) [hF : IsMorphismOfSites J K F]
variable [InitiallySmall (F ⋙ p.fiber).Elements]
variable {A : Type uA} [Category.{vA} A] [HasProducts.{w} A]
variable [HasColimitsOfSize.{w, w} A]
variable [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fiber comparison is the mate of the identity on the skyscraper right adjoints. -/
theorem sheafFiberComapIso_hom_homEquiv (M : Sheaf J A) {N : A}
    (h : (F.sheafPullback A J K ⋙ p.sheafFiber).obj M ⟶ N) :
    (p.comapOfMorphismOfSites (J := J) F).skyscraperSheafAdjunction.homEquiv M N
      ((p.sheafFiberComapIsoOfMorphismOfSites F A).hom.app M ≫ h) =
    ((F.sheafAdjunctionContinuous A J K).comp p.skyscraperSheafAdjunction).homEquiv M N h := by
  let a := (F.sheafAdjunctionContinuous A J K).comp p.skyscraperSheafAdjunction
  let b := (p.comapOfMorphismOfSites (J := J) F).skyscraperSheafAdjunction (A := A)
  have hu := unit_conjugateEquiv_symm a b (𝟙 _) M
  change a.unit.app M ≫ 𝟙 _ =
    b.unit.app M ≫ (p.comapOfMorphismOfSites (J := J) F).skyscraperSheafFunctor.map
      ((p.sheafFiberComapIsoOfMorphismOfSites F A).hom.app M) at hu
  rw [Category.comp_id] at hu
  rw [b.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    ← hu, Adjunction.homEquiv_unit]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- After transposing a sheaf map, the fiber comparison carries each germ to its image germ. -/
theorem sheafFiberComapIso_hom_germ (M : Sheaf J A) (N : Sheaf K A)
    (g : (F.sheafPullback A J K).obj M ⟶ N) (U : C) (x : p.fiber.obj (F.obj U)) :
    (p.comapOfMorphismOfSites (J := J) F).toPresheafFiber U x M.obj ≫
        ((p.sheafFiberComapIsoOfMorphismOfSites F A).hom.app M ≫ p.sheafFiber.map g) =
      ((F.sheafAdjunctionContinuous A J K).homEquiv M N g).hom.app (op U) ≫
        p.toPresheafFiber (F.obj U) x N.obj := by
  have hh := sheafFiberComapIso_hom_homEquiv p F M (p.sheafFiber.map g)
  rw [Adjunction.comp_homEquiv] at hh
  have hp : p.skyscraperSheafAdjunction.homEquiv _ _ (p.sheafFiber.map g) =
      g ≫ p.skyscraperSheafAdjunction.unit.app N := by
    simpa only [Category.comp_id, Adjunction.homEquiv_id] using
      p.skyscraperSheafAdjunction.homEquiv_naturality_left g (𝟙 (p.sheafFiber.obj N))
  change _ = (F.sheafAdjunctionContinuous A J K).homEquiv _ _
    (p.skyscraperSheafAdjunction.homEquiv _ _ (p.sheafFiber.map g)) at hh
  rw [hp] at hh
  conv_rhs at hh => rw [Adjunction.homEquiv_naturality_right]
  have hπ := congrArg (fun k : M ⟶ (p.comapOfMorphismOfSites (J := J) F).skyscraperSheaf
      (p.sheafFiber.obj N) => k.hom.app (op U) ≫ Pi.π _ x) hh
  have hunit : (p.skyscraperSheafAdjunction.unit.app N).hom.app (op (F.obj U)) ≫
      Pi.π _ x = p.toPresheafFiber (F.obj U) x N.obj := by
    change (p.skyscraperPresheafHomEquiv (𝟙 (p.sheafFiber.obj N))).app (op (F.obj U)) ≫
      Pi.π _ x = _
    erw [skyscraperPresheafHomEquiv_app_π, Category.comp_id]
    rfl
  change _ = ((((F.sheafAdjunctionContinuous A J K).homEquiv M N) g).hom.app (op U) ≫
    (p.skyscraperSheafAdjunction.unit.app N).hom.app (op (F.obj U))) ≫ Pi.π _ x at hπ
  rw [Category.assoc, hunit] at hπ
  have heq : (((p.comapOfMorphismOfSites (J := J) F).skyscraperSheafAdjunction.homEquiv M _)
      ((p.sheafFiberComapIsoOfMorphismOfSites F A).hom.app M ≫ p.sheafFiber.map g)).hom =
      (p.comapOfMorphismOfSites (J := J) F).skyscraperPresheafHomEquiv
        ((p.sheafFiberComapIsoOfMorphismOfSites F A).hom.app M ≫ p.sheafFiber.map g) :=
    (p.comapOfMorphismOfSites (J := J) F).skyscraperSheafAdjunction_homEquiv_apply_hom _
  rw [heq] at hπ
  erw [skyscraperPresheafHomEquiv_app_π] at hπ
  exact hπ
end CategoryTheory.GrothendieckTopology.Point

namespace RingedSite.Hom

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O' : Sheaf JD CommRingCat.{w}}
variable (f : RingedSite.Hom (RingedSite.ofCommRingSheaf JC O)
  (RingedSite.ofCommRingSheaf JD O'))
variable (p : GrothendieckTopology.Point.{w} JC)
variable [InitiallySmall (f.base ⋙ p.fiber).Elements]

/-- The image `f(p)` of a point under a morphism of commutative ringed sites, obtained by the
canonical comap along the contravariant base functor. -/
@[stacks 05V5 "image point"]
abbrev pointMap : GrothendieckTopology.Point.{w} JD :=
  p.comapOfMorphismOfSites (J := JD) f.base (hF := f.isMorphismOfSites)

variable [(f.base.sheafPushforwardContinuous CommRingCat.{w} JD JC).IsRightAdjoint]

/-- The coefficient-generic point-comap comparison specialized to commutative-ring-valued
sheaves. -/
noncomputable abbrev commRingFiberIso :
    (pointMap f p).sheafFiber ≅
      f.base.sheafPullback CommRingCat.{w} JD JC ⋙ p.sheafFiber :=
  p.sheafFiberComapIsoOfMorphismOfSites (J := JD) f.base CommRingCat
    (hF := f.isMorphismOfSites)

/-- The canonical map `O'_{f(p)} ⟶ O_p` on commutative stalk rings. -/
@[stacks 05V5 "stalk ring map"]
noncomputable abbrev stalkMap :
    (pointMap f p).stalkCommRing O' ⟶ p.stalkCommRing O :=
  (commRingFiberIso f p).hom.app O' ≫
    p.stalkCommRingMap (inverseImageStructureSheafMap f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical stalk map carries a germ to the germ of the structure-sheaf map.
This is an equality of the specified maps, independently of module pullback. -/
theorem stalkMap_germ_apply (U : D) (x : p.fiber.obj (f.base.obj U))
    (r : O'.obj.obj (Opposite.op U)) :
    (stalkMap f p).hom (((pointMap f p).toPresheafFiber U x O'.obj).hom r) =
      (p.toPresheafFiber (f.base.obj U) x O.obj).hom
        ((f.structureSheafMap.hom.app (Opposite.op U)).hom r) := by
  have h := p.sheafFiberComapIso_hom_germ (hF := f.isMorphismOfSites) f.base O' O
    (inverseImageStructureSheafMap f) U x
  simp only [inverseImageStructureSheafMap, Equiv.apply_symm_apply] at h
  have he := Functor.map_preimage
    (sheafCompose JD (forget₂ CommRingCat.{w} RingCat.{w}))
    (underlyingStructureSheafMap f)
  have he' := congrArg (fun k => (k.hom.app (Opposite.op U)).hom r) he
  exact (ConcreteCategory.congr_hom h r).trans
    (congrArg (fun a => (p.toPresheafFiber (f.base.obj U) x O.obj).hom a) he')

end RingedSite.Hom
