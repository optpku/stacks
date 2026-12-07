module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso

@[expose] public section

/-!
# Coherence for the pseudofunctor associated to a cleavage

These are the three proof-valued obligations needed to assemble the chosen reindexing
functors and their canonical comparison isomorphisms into a pseudofunctor.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private theorem transport_cartesian {U V : C} {f g : V ⟶ U} (h : f = g)
    (x : Fiber p U) :
    (eqToHom (congrArg (fun r ↦ χ.reindexObj r x) h)).1 ≫ χ.cartesianHom g x =
      χ.cartesianHom f x := by
  cases h
  exact Category.id_comp _

private theorem fiber_comp_val {U : C} {x y z : Fiber p U}
    (φ : x ⟶ y) (ψ : y ⟶ z) : (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

private theorem fiber_id_val {U : C} (x : Fiber p U) :
    (𝟙 x : x ⟶ x).1 = 𝟙 x.1 := rfl

private theorem cartesian_ext {U V : C} (f : V ⟶ U)
    {x : Fiber p U} {y : Fiber p V} {φ ψ : y ⟶ χ.reindexObj f x}
    (h : φ.1 ≫ χ.cartesianHom f x = ψ.1 ≫ χ.cartesianHom f x) : φ = ψ := by
  letI : p.IsStronglyCartesian f (χ.cartesianHom f x) :=
    (χ.reindexLift f x).isStronglyCartesian
  letI := φ.2
  letI := ψ.2
  apply Fiber.hom_ext
  exact IsCartesian.ext p f (χ.cartesianHom f x) φ.1 ψ.1 h

/-- The associativity coherence for the pseudofunctor of fibers. -/
theorem toPseudofunctor.map₂.associator
    {U V W X : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (h : W ⟶ X) :
    (Cat.Hom.isoMk (Reindex.compIso χ (f ≫ g).unop h.unop)).hom ≫
        (Cat.Hom.isoMk (Reindex.compIso χ f.unop g.unop)).hom ▷
            ((h.unop)⁎[χ]).toCatHom ≫
          (α_ (((f.unop)⁎[χ]).toCatHom) (((g.unop)⁎[χ]).toCatHom)
            (((h.unop)⁎[χ]).toCatHom)).hom ≫
            ((f.unop)⁎[χ]).toCatHom ◁
              (Cat.Hom.isoMk (Reindex.compIso χ g.unop h.unop)).inv ≫
              (Cat.Hom.isoMk (Reindex.compIso χ f.unop (g ≫ h).unop)).inv =
      eqToHom (congrArg (fun k ↦ ((k.unop)⁎[χ]).toCatHom)
        (Category.assoc f g h)) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [Cat.Hom₂.comp_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
    Cat.eqToHom_app]
  change (Reindex.compIsoApp χ (g.unop ≫ f.unop) h.unop x).hom ≫
      (χ.reindex h.unop).map (Reindex.compIsoApp χ f.unop g.unop x).hom ≫
      𝟙 _ ≫ (Reindex.compIsoApp χ g.unop h.unop ((χ.reindex f.unop).obj x)).inv ≫
      (Reindex.compIsoApp χ f.unop (h.unop ≫ g.unop) x).inv =
    eqToHom (congrArg (fun r ↦ χ.reindexObj r x)
      (Category.assoc h.unop g.unop f.unop).symm)
  apply (cancel_mono (Reindex.compIsoApp χ f.unop (h.unop ≫ g.unop) x).hom).1
  apply (cancel_mono
    (Reindex.compIsoApp χ g.unop h.unop ((χ.reindex f.unop).obj x)).hom).1
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  letI : p.IsStronglyCartesian f.unop (χ.cartesianHom f.unop x) :=
    (χ.reindexLift f.unop x).isStronglyCartesian
  letI : p.IsStronglyCartesian g.unop
      (χ.cartesianHom g.unop ((χ.reindex f.unop).obj x)) :=
    (χ.reindexLift g.unop ((χ.reindex f.unop).obj x)).isStronglyCartesian
  letI : p.IsStronglyCartesian h.unop
      (χ.cartesianHom h.unop ((χ.reindex g.unop).obj ((χ.reindex f.unop).obj x))) :=
    (χ.reindexLift h.unop ((χ.reindex g.unop).obj ((χ.reindex f.unop).obj x))).isStronglyCartesian
  apply Fiber.hom_ext
  apply IsCartesian.ext p (h.unop ≫ g.unop ≫ f.unop)
    (χ.cartesianHom h.unop ((χ.reindex g.unop).obj ((χ.reindex f.unop).obj x)) ≫
      χ.cartesianHom g.unop ((χ.reindex f.unop).obj x) ≫ χ.cartesianHom f.unop x)
  simp only [Fiber.fiberInclusion, fiber_comp_val, fiber_id_val, reindex,
    Category.assoc, reindexMap.fac_assoc,
    Reindex.compIsoApp.hom.fac, Reindex.compIsoApp.hom.fac_assoc]
  exact (transport_cartesian χ (Category.assoc h.unop g.unop f.unop).symm x).symm
/- Proof strategy: use `Cat.Hom₂.ext` objectwise and postcompose with the chosen cartesian
arrow. Successively rewrite with `Reindex.compIsoApp.hom.fac`, its inverse orientation, and
`reindexMap.fac`; the remaining equality is transport along `Category.assoc`. -/

/-- The left-unit coherence for the pseudofunctor of fibers. -/
theorem toPseudofunctor.map₂.leftUnitor
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (Cat.Hom.isoMk (Reindex.compIso χ (𝟙 U).unop f.unop)).hom ≫
        (Cat.Hom.isoMk ((Reindex.idIso χ (unop U)).symm)).hom ▷
            ((f.unop)⁎[χ]).toCatHom ≫
          (λ_ (((f.unop)⁎[χ]).toCatHom)).hom =
      eqToHom (congrArg (fun k ↦ ((k.unop)⁎[χ]).toCatHom)
        (Category.id_comp f)) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [Cat.Hom₂.comp_app, Cat.Hom.isoMk_hom, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.eqToHom_app]
  change (Reindex.compIsoApp χ (𝟙 (unop U)) f.unop x).hom ≫
      (χ.reindex f.unop).map (Reindex.idIsoApp χ (unop U) x).inv ≫ 𝟙 _ =
    eqToHom (congrArg (fun r ↦ χ.reindexObj r x) (Category.comp_id f.unop))
  apply cartesian_ext χ f.unop
  simp only [fiber_comp_val, fiber_id_val, reindex, Category.assoc, Category.id_comp,
    Reindex.idIsoApp.inv.eq_cartesianHom, reindexMap.fac,
    Reindex.compIsoApp.hom.fac]
  exact (transport_cartesian χ (Category.comp_id f.unop) x).symm
/- Proof strategy: use `Cat.Hom₂.ext` and `cartesianHom.ext`; after postcomposition,
`reindexMap.fac`, `Reindex.idIsoApp.inv.eq_cartesianHom`, and
`Reindex.compIsoApp.hom.fac` identify both sides with the same chosen pullback arrow. -/

/-- The right-unit coherence for the pseudofunctor of fibers. -/
theorem toPseudofunctor.map₂.rightUnitor
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (Cat.Hom.isoMk (Reindex.compIso χ f.unop (𝟙 V).unop)).hom ≫
        ((f.unop)⁎[χ]).toCatHom ◁
          (Cat.Hom.isoMk ((Reindex.idIso χ (unop V)).symm)).hom ≫
          (ρ_ (((f.unop)⁎[χ]).toCatHom)).hom =
      eqToHom (congrArg (fun k ↦ ((k.unop)⁎[χ]).toCatHom)
        (Category.comp_id f)) := by
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  simp only [Cat.Hom₂.comp_app, Cat.Hom.isoMk_hom, Cat.whiskerLeft_app,
    Cat.rightUnitor_hom_app, Cat.eqToHom_app]
  change (Reindex.compIsoApp χ f.unop (𝟙 (unop V)) x).hom ≫
      (Reindex.idIsoApp χ (unop V) ((χ.reindex f.unop).obj x)).inv ≫ 𝟙 _ =
    eqToHom (congrArg (fun r ↦ χ.reindexObj r x) (Category.id_comp f.unop))
  apply cartesian_ext χ f.unop
  simp only [fiber_comp_val, fiber_id_val, reindex, Category.assoc, Category.id_comp,
    Reindex.idIsoApp.inv.eq_cartesianHom, Reindex.compIsoApp.hom.fac]
  exact (transport_cartesian χ (Category.id_comp f.unop) x).symm
/- Proof strategy: argue as for the left unit, now using the right-whiskered unit component.
The factorization API reduces both sides to the cartesian arrow over
`𝟙 (unop V) ≫ f.unop`, and `Category.comp_id` supplies the final transport. -/

end Functor.Cleavage

end CategoryTheory
