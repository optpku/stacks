module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-presheaf maps of universe-polymorphic cartesian functors

A cartesian based functor between fibred projections acts on their canonical Hom-presheaves.
When the two total categories have different morphism universes, the two presheaves are compared
after the minimal common `ULift` of their values.

The `Explicit` namespace is the choice-free owner: it takes source and target cleavages as data.
The `Chosen` namespace specializes this construction to `Functor.Cleavage.ofIsFibered`.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

namespace CartesianBasedFunctor.HomPresheaf.Explicit

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section MapImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The component at a slice object of the common-universe Hom-presheaf map induced by a
cartesian based functor and explicit source and target cleavages.

On a lifted section, the map removes `ULift`, applies the fiber functor, conjugates by the two
cartesian reindexing comparisons, and lifts the result back to the common universe. -/
private noncomputable def mapApp
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U : C} (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ) :
    (((χ₁.toPseudofunctor).presheafHom x y) ⋙
      (uliftFunctor.{max vS₁ vS₂, vS₁} :
        Type vS₁ ⥤ Type (max vS₁ vS₂))).obj W ⟶
    (((χ₂.toPseudofunctor).presheafHom
      ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)) ⋙
      (uliftFunctor.{max vS₁ vS₂, vS₂} :
        Type vS₂ ⥤ Type (max vS₁ vS₂))).obj W :=
  ↾fun δ ↦ ULift.up (
    (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom x).hom ≫
      (F.fiberFunctor W.unop.left).map δ.down ≫
        (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom y).inv)

/-- Composition coherence follows from the unique cartesian factorization. -/
private theorem mapCompIso
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p₁.Fiber U) :
    Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x) ≪≫
        (χ₂.reindex g).mapIso (Reindex.mapIso F χ₁ χ₂ f x) ≪≫
        Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x) =
      Reindex.mapIso F χ₁ χ₂ (g ≫ f) x ≪≫
        (F.fiberFunctor W).mapIso (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x) := by
  letI := Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f x)
    (χ₁.reindexLift f x).isStronglyCartesian
  letI := Map.stronglyCartesianOfLift F g
    (χ₁.cartesianHom g ((χ₁.reindex f).obj x))
    (χ₁.reindexLift g ((χ₁.reindex f).obj x)).isStronglyCartesian
  apply Iso.ext
  let φ := (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x) ≪≫
    (χ₂.reindex g).mapIso (Reindex.mapIso F χ₁ χ₂ f x) ≪≫
    Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).hom
  let ψ := (Reindex.mapIso F χ₁ χ₂ (g ≫ f) x ≪≫
    (F.fiberFunctor W).mapIso (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x)).hom
  letI := φ.2
  letI := ψ.2
  apply Functor.Fiber.hom_ext
  apply Functor.IsStronglyCartesian.ext p₂ (g ≫ f)
    (F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
      F.toFunctor.map (χ₁.cartesianHom f x)) (𝟙 W)
  change φ.1 ≫ (F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
      F.toFunctor.map (χ₁.cartesianHom f x)) = ψ.1 ≫ _
  change ((Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
      ((χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).hom).1 ≫
      (Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).hom.1) ≫
      (F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
        F.toFunctor.map (χ₁.cartesianHom f x)) =
    ((Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).hom.1 ≫
      F.toFunctor.map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom.1) ≫
      (F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
        F.toFunctor.map (χ₁.cartesianHom f x))
  have hc := Reindex.mapIso.hom.fac F χ₁ χ₂ g ((χ₁.reindex f).obj x)
  have hr := Functor.Cleavage.reindex.map_fac χ₂ g (Reindex.mapIso F χ₁ χ₂ f x).hom
  have hf := Reindex.mapIso.hom.fac F χ₁ χ₂ f x
  have ha := Functor.Cleavage.Reindex.compIsoApp.hom.fac χ₂ f g ((F.fiberFunctor U).obj x)
  have hb := congrArg F.toFunctor.map (Functor.Cleavage.Reindex.compIsoApp.hom.fac χ₁ f g x)
  simp only [Functor.map_comp] at hb
  have hleft :
      (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
        ((χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).hom).1 ≫
        (Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).hom.1 ≫
        F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
        F.toFunctor.map (χ₁.cartesianHom f x) =
      χ₂.cartesianHom (g ≫ f) ((F.fiberFunctor U).obj x) := by
    calc
      _ = (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
          ((χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).hom).1 ≫
          χ₂.cartesianHom g ((F.fiberFunctor V).obj ((χ₁.reindex f).obj x)) ≫
          F.toFunctor.map (χ₁.cartesianHom f x) := by
        simpa only [Category.assoc, Functor.Cleavage.reindex.obj] using congrArg (fun k =>
          (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
            ((χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).hom).1 ≫ k ≫
            F.toFunctor.map (χ₁.cartesianHom f x)) hc
      _ = (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
          χ₂.cartesianHom g ((χ₂.reindex f).obj ((F.fiberFunctor U).obj x)) ≫
          (Reindex.mapIso F χ₁ χ₂ f x).hom.1 ≫ F.toFunctor.map (χ₁.cartesianHom f x) := by
        simpa only [Category.assoc, Functor.Cleavage.reindex.obj] using congrArg (fun k =>
          (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
            k ≫ F.toFunctor.map (χ₁.cartesianHom f x)) hr
      _ = (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
          χ₂.cartesianHom g ((χ₂.reindex f).obj ((F.fiberFunctor U).obj x)) ≫
          χ₂.cartesianHom f ((F.fiberFunctor U).obj x) :=
        congrArg (fun k =>
          (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom.1 ≫
            χ₂.cartesianHom g ((χ₂.reindex f).obj ((F.fiberFunctor U).obj x)) ≫ k) hf
      _ = _ := ha
  have hright :
      (Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).hom.1 ≫
        F.toFunctor.map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom.1 ≫
        F.toFunctor.map (χ₁.cartesianHom g ((χ₁.reindex f).obj x)) ≫
        F.toFunctor.map (χ₁.cartesianHom f x) =
      χ₂.cartesianHom (g ≫ f) ((F.fiberFunctor U).obj x) :=
    (congrArg ((Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).hom.1 ≫ ·) hb).trans
      (Reindex.mapIso.hom.fac F χ₁ χ₂ (g ≫ f) x)
  simpa only [Category.assoc, Functor.Cleavage.reindex.obj] using hleft.trans hright.symm

/-- The conjugation formula commutes with restriction along a specified composite. -/
private theorem mapPullHom
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U) (h : g ≫ f = gf)
    (x y : p₁.Fiber U) (δ : (χ₁.reindex f).obj x ⟶ (χ₁.reindex f).obj y) :
    (Reindex.mapIso F χ₁ χ₂ gf x).hom ≫
        (F.fiberFunctor W).map
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := χ₁.toPseudofunctor)
            δ g gf gf h h) ≫ (Reindex.mapIso F χ₁ χ₂ gf y).inv =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := χ₂.toPseudofunctor)
        ((Reindex.mapIso F χ₁ χ₂ f x).hom ≫ (F.fiberFunctor V).map δ ≫
          (Reindex.mapIso F χ₁ χ₂ f y).inv) g gf gf h h := by
  subst gf
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [show χ₁.toPseudofunctor.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc _ =
      χ₁.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc from
        χ₁.toPseudofunctor.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc,
    show χ₂.toPseudofunctor.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc _ =
      χ₂.toPseudofunctor.mapComp f.op.toLoc g.op.toLoc from
        χ₂.toPseudofunctor.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  simp only [Functor.Cleavage.toPseudofunctor.mapComp.hom.app,
    Functor.Cleavage.toPseudofunctor.mapComp.inv.app]
  change (Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).hom ≫
      (F.fiberFunctor W).map ((Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom ≫
        (χ₁.reindex g).map δ ≫ (Functor.Cleavage.Reindex.compIsoApp χ₁ f g y).inv) ≫
      (Reindex.mapIso F χ₁ χ₂ (g ≫ f) y).inv =
    (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom ≫
      (χ₂.reindex g).map ((Reindex.mapIso F χ₁ χ₂ f x).hom ≫
        (F.fiberFunctor V).map δ ≫ (Reindex.mapIso F χ₁ χ₂ f y).inv) ≫
      (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj y)).inv
  have hx := congrArg Iso.hom (mapCompIso F χ₁ χ₂ f g x)
  have hy := congrArg Iso.inv (mapCompIso F χ₁ χ₂ f g y)
  change (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj x)).hom ≫
      (χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f x).hom ≫
      (Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj x)).hom =
    (Reindex.mapIso F χ₁ χ₂ (g ≫ f) x).hom ≫
      (F.fiberFunctor W).map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g x).hom at hx
  change ((Reindex.mapIso F χ₁ χ₂ g ((χ₁.reindex f).obj y)).inv ≫
      (χ₂.reindex g).map (Reindex.mapIso F χ₁ χ₂ f y).inv) ≫
      (Functor.Cleavage.Reindex.compIsoApp χ₂ f g ((F.fiberFunctor U).obj y)).inv =
    (F.fiberFunctor W).map (Functor.Cleavage.Reindex.compIsoApp χ₁ f g y).inv ≫
      (Reindex.mapIso F χ₁ χ₂ (g ≫ f) y).inv at hy
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hx, ← hy]
  simp only [Category.assoc]
  rw [reassoc_of% (Reindex.mapIso.inv.naturality F χ₁ χ₂ g δ)]
  simp only [Iso.hom_inv_id_assoc]

/-- The construction-level component functions are natural in the opposite slice variable. -/
private theorem mapAppNaturality
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U : C} (x y : p₁.Fiber U) :
    ∀ ⦃W₁ W₂ : (Over U)ᵒᵖ⦄ (α : W₁ ⟶ W₂),
      (((χ₁.toPseudofunctor).presheafHom x y) ⋙
          (uliftFunctor.{max vS₁ vS₂, vS₁} :
            Type vS₁ ⥤ Type (max vS₁ vS₂))).map α ≫
        mapApp F χ₁ χ₂ x y W₂ =
      mapApp F χ₁ χ₂ x y W₁ ≫
        (((χ₂.toPseudofunctor).presheafHom
          ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)) ⋙
          (uliftFunctor.{max vS₁ vS₂, vS₂} :
            Type vS₂ ⥤ Type (max vS₁ vS₂))).map α := by
  intro W₁ W₂ α
  ext δ
  apply ULift.ext
  exact mapPullHom F χ₁ χ₂ W₁.unop.hom α.unop.left W₂.unop.hom
    (Over.w α.unop) x y δ.down

/-- A universe-polymorphic cartesian based functor induces a map between the two canonical
Hom-presheaves after lifting their values to the minimal common universe. -/
@[stacks 042V "explicit-cleavage heterogeneous Hom-presheaf map"]
noncomputable def map
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U : C} (x y : p₁.Fiber U) :
    ((χ₁.toPseudofunctor).presheafHom x y) ⋙
        (uliftFunctor.{max vS₁ vS₂, vS₁} :
          Type vS₁ ⥤ Type (max vS₁ vS₂)) ⟶
      ((χ₂.toPseudofunctor).presheafHom
        ((F.fiberFunctor U).obj x) ((F.fiberFunctor U).obj y)) ⋙
        (uliftFunctor.{max vS₁ vS₂, vS₂} :
          Type vS₂ ⥤ Type (max vS₁ vS₂)) where
  app W := mapApp F χ₁ χ₂ x y W
  naturality := mapAppNaturality F χ₁ χ₂ x y

end MapImplementation

namespace map

/-- A component of the explicit-cleavage Hom-presheaf map is the lifted conjugation function. -/
@[simp, stacks 042V "component of explicit-cleavage Hom-presheaf map"]
theorem app
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U : C} (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ) :
    (map F χ₁ χ₂ x y).app W = ↾fun δ ↦ ULift.up (
      (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom x).hom ≫
        (F.fiberFunctor W.unop.left).map δ.down ≫
          (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom y).inv) := rfl

/-- Pointwise, the explicit-cleavage Hom-presheaf map is the lifted conjugation of the fiber
functor's action by the cartesian reindexing comparisons. -/
@[simp, stacks 042V "pointwise explicit-cleavage Hom-presheaf map"]
theorem app.apply
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    {U : C} (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ)
    (δ : (((χ₁.toPseudofunctor).presheafHom x y) ⋙
      (uliftFunctor.{max vS₁ vS₂, vS₁} :
        Type vS₁ ⥤ Type (max vS₁ vS₂))).obj W) :
    (map F χ₁ χ₂ x y).app W δ = ULift.up (
      (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom x).hom ≫
        (F.fiberFunctor W.unop.left).map δ.down ≫
          (CartesianBasedFunctor.Reindex.mapIso F χ₁ χ₂ W.unop.hom y).inv) := rfl

/-- Fiberwise full faithfulness is sufficient for every explicit-cleavage common-universe
Hom-presheaf map to be an isomorphism. -/
@[stacks 042V "fiberwise full faithfulness gives explicit Hom-presheaf isomorphisms"]
theorem isIso_of_fiberwiseFullyFaithful
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (hF : ∀ V : C, Nonempty (F.fiberFunctor V).FullyFaithful)
    {U : C} (x y : p₁.Fiber U) :
    IsIso (map F χ₁ χ₂ x y) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro W
  obtain ⟨h⟩ := hF W.unop.left
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  exact ((Equiv.ulift.trans h.homEquiv).trans
    ((Iso.homCongr
      (Reindex.mapIso F χ₁ χ₂ W.unop.hom x).symm
      (Reindex.mapIso F χ₁ χ₂ W.unop.hom y).symm).trans Equiv.ulift.symm)).bijective

/-- Full faithfulness restricts to each standard fiber, since the based functor reflects
which base arrow a morphism lifts. -/
private theorem fullyFaithfulOnFibers
    (F : CartesianBasedFunctor p₁ p₂) (hF : F.toFunctor.FullyFaithful) (U : C) :
    Nonempty (F.fiberFunctor U).FullyFaithful := by
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
  intro x y
  constructor
  · intro φ ψ h
    apply Subtype.ext
    exact hF.map_injective (congrArg Subtype.val h)
  · intro φ
    let ψ := hF.preimage φ.1
    have hψ : F.toFunctor.map ψ = φ.1 := hF.map_preimage φ.1
    letI : p₂.IsHomLift (𝟙 U) (F.toFunctor.map ψ) := by rw [hψ]; exact φ.2
    letI : p₁.IsHomLift (𝟙 U) ψ :=
      (BasedFunctor.isHomLift_iff F.toBasedFunctor (𝟙 U) ψ).mp
        (show p₂.IsHomLift (𝟙 U) (F.toFunctor.map ψ) from inferInstance)
    exact ⟨⟨ψ, inferInstance⟩, Subtype.ext hψ⟩

/-- Fiberwise full faithfulness controls all arrows via vertical-cartesian factorization. -/
private theorem fullyFaithfulOfFibers
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage)
    (hF : ∀ U : C, Nonempty (F.fiberFunctor U).FullyFaithful) :
    Nonempty F.toFunctor.FullyFaithful := by
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
  intro a b
  let x : p₁.Fiber (p₁.obj a) := ⟨a, rfl⟩
  let y : p₁.Fiber (p₁.obj b) := ⟨b, rfl⟩
  obtain ⟨h⟩ := hF (p₁.obj a)
  constructor
  · intro φ ψ heq
    let f := p₁.map φ
    letI : p₂.IsHomLift f (F.toFunctor.map φ) :=
      (BasedFunctor.isHomLift_iff F.toBasedFunctor f φ).mpr (IsHomLift.map p₁ φ)
    letI : p₂.IsHomLift f (F.toFunctor.map ψ) := heq ▸ inferInstance
    letI : p₁.IsHomLift f ψ := (BasedFunctor.isHomLift_iff F.toBasedFunctor f ψ).mp
      (show p₂.IsHomLift f (F.toFunctor.map ψ) from inferInstance)
    letI : p₁.IsHomLift (𝟙 (p₁.obj a) ≫ f) φ :=
      IsHomLift.lift_id_comp p₁ f φ
    letI : p₁.IsHomLift (𝟙 (p₁.obj a) ≫ f) ψ :=
      IsHomLift.lift_id_comp p₁ f ψ
    let δ : x ⟶ (χ₁.reindex f).obj y :=
      ⟨χ₁.cartesianFactor f (𝟙 _) y φ, Functor.Cleavage.cartesianFactor.isHomLift _ _ _ _ _⟩
    let ε : x ⟶ (χ₁.reindex f).obj y :=
      ⟨χ₁.cartesianFactor f (𝟙 _) y ψ, Functor.Cleavage.cartesianFactor.isHomLift _ _ _ _ _⟩
    letI := Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f y)
      (χ₁.reindexLift f y).isStronglyCartesian
    have hδε : (F.fiberFunctor (p₁.obj a)).map δ =
        (F.fiberFunctor (p₁.obj a)).map ε := by
      letI := ((F.fiberFunctor (p₁.obj a)).map δ).2
      letI := ((F.fiberFunctor (p₁.obj a)).map ε).2
      apply Subtype.ext
      apply Functor.IsStronglyCartesian.ext p₂ f
        (F.toFunctor.map (χ₁.cartesianHom f y)) (𝟙 (p₁.obj a))
      change F.toFunctor.map δ.1 ≫ _ = F.toFunctor.map ε.1 ≫ _
      rw [← F.toFunctor.map_comp, ← F.toFunctor.map_comp]
      exact (congrArg F.toFunctor.map (Functor.Cleavage.cartesianFactor.fac χ₁ f (𝟙 _) y φ)).trans
        (heq.trans (congrArg F.toFunctor.map
          (Functor.Cleavage.cartesianFactor.fac χ₁ f (𝟙 _) y ψ)).symm)
    have hv := congrArg Subtype.val (h.map_injective hδε)
    exact (Functor.Cleavage.cartesianFactor.fac χ₁ f (𝟙 _) y φ).symm.trans
      ((congrArg (· ≫ χ₁.cartesianHom f y) hv).trans
        (Functor.Cleavage.cartesianFactor.fac χ₁ f (𝟙 _) y ψ))
  · intro φ
    let f : p₁.obj a ⟶ p₁.obj b :=
      eqToHom (F.toBasedFunctor.w_obj a).symm ≫ p₂.map φ ≫
        eqToHom (F.toBasedFunctor.w_obj b)
    letI : p₂.IsHomLift f φ := IsHomLift.of_fac p₂ f φ
      (F.toBasedFunctor.w_obj a) (F.toBasedFunctor.w_obj b) rfl
    letI := Map.stronglyCartesianOfLift F f (χ₁.cartesianHom f y)
      (χ₁.reindexLift f y).isStronglyCartesian
    let δ := Functor.IsStronglyCartesian.map p₂ f
      (F.toFunctor.map (χ₁.cartesianHom f y)) (Category.id_comp f).symm φ
    let δf : (F.fiberFunctor (p₁.obj a)).obj x ⟶
        (F.fiberFunctor (p₁.obj a)).obj ((χ₁.reindex f).obj y) := ⟨δ, inferInstance⟩
    obtain ⟨ε, hε⟩ := h.map_surjective δf
    refine ⟨ε.1 ≫ χ₁.cartesianHom f y, ?_⟩
    rw [F.toFunctor.map_comp]
    change F.toFunctor.map ε.1 ≫ _ = φ
    rw [show F.toFunctor.map ε.1 = δ from congrArg Subtype.val hε]
    exact Functor.IsStronglyCartesian.fac p₂ f
      (F.toFunctor.map (χ₁.cartesianHom f y)) (Category.id_comp f).symm φ

/-- Evaluation at the identity slice detects full faithfulness on the original fiber. -/
private theorem fibersOfHomIso
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (hF : ∀ {U : C} (x y : p₁.Fiber U), IsIso (map F χ₁ χ₂ x y)) (U : C) :
    Nonempty (F.fiberFunctor U).FullyFaithful := by
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
  intro x y
  let ex := Functor.Cleavage.Reindex.idIsoApp χ₁ U x
  let ey := Functor.Cleavage.Reindex.idIsoApp χ₁ U y
  let cx := Reindex.mapIso F χ₁ χ₂ (𝟙 U) x
  let cy := Reindex.mapIso F χ₁ χ₂ (𝟙 U) y
  let W := op (Over.mk (𝟙 U))
  letI := hF x y
  have hb := (CategoryTheory.isIso_iff_bijective ((map F χ₁ χ₂ x y).app W)).mp inferInstance
  let e := (Iso.homCongr cx.symm cy.symm).trans Equiv.ulift.symm
  have hpull : Function.Bijective
      ((F.fiberFunctor U).map : ((χ₁.reindex (𝟙 U)).obj x ⟶
        (χ₁.reindex (𝟙 U)).obj y) → _) := by
    apply (Function.Bijective.of_comp_iff _ Equiv.ulift.bijective).mp
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    exact hb
  let e₁ := Iso.homCongr ex ey
  let e₂ := Iso.homCongr ((F.fiberFunctor U).mapIso ex) ((F.fiberFunctor U).mapIso ey)
  have hcomp : (fun δ => (F.fiberFunctor U).map (e₁ δ)) =
      e₂ ∘ ((F.fiberFunctor U).map : (x ⟶ y) → _) := by
    funext δ
    simp [e₁, e₂, Iso.homCongr, Functor.map_comp]
  have hb' := hpull.comp e₁.bijective
  rw [show ((F.fiberFunctor U).map ∘ e₁) = e₂ ∘
      ((F.fiberFunctor U).map : (x ⟶ y) → _) from hcomp] at hb'
  exact (Function.Bijective.of_comp_iff' e₂.bijective _).mp hb'

/-- A cartesian based functor is fully faithful exactly when all common-universe
Hom-presheaf maps formed using explicit source and target cleavages are isomorphisms. -/
@[stacks 04WQ "heterogeneous full faithfulness via explicit Hom-presheaf maps"]
theorem fullyFaithful_iff_isIso
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage) :
    Nonempty F.toFunctor.FullyFaithful ↔
      ∀ {U : C} (x y : p₁.Fiber U), IsIso (map F χ₁ χ₂ x y) := by
  constructor
  · rintro ⟨hF⟩ U x y
    exact isIso_of_fiberwiseFullyFaithful F χ₁ χ₂ (fullyFaithfulOnFibers F hF) x y
  · intro hF
    exact fullyFaithfulOfFibers F χ₁ (fibersOfHomIso F χ₁ χ₂ hF)

/-- An equivalence over the base induces isomorphisms on all explicit-cleavage Hom-presheaves
after the minimal common universe lift. -/
@[stacks 02ZA "heterogeneous Hom-presheaf invariance"]
theorem isIso_of_isEquivalence
    (F : CartesianBasedFunctor p₁ p₂) (χ₁ : p₁.Cleavage) (χ₂ : p₂.Cleavage)
    (hF : F.toBasedFunctor.IsEquivalence)
    {U : C} (x y : p₁.Fiber U) :
    IsIso (map F χ₁ χ₂ x y) := by
  obtain ⟨e⟩ := hF.nonempty
  apply isIso_of_fiberwiseFullyFaithful F χ₁ χ₂ _ x y
  intro V
  letI : (F.fiberFunctor V).IsEquivalence :=
    Functor.IsEquivalence.mk' (e.inverse.fiberFunctor V)
      ((BasedCategory.fiberFunctor (BasedCategory.ofFunctor p₁)
        (BasedCategory.ofFunctor p₁) V).mapIso e.unitIso)
      ((BasedCategory.fiberFunctor (BasedCategory.ofFunctor p₂)
        (BasedCategory.ofFunctor p₂) V).mapIso e.counitIso)
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

end map

end CartesianBasedFunctor.HomPresheaf.Explicit

namespace CartesianBasedFunctor.HomPresheaf.Chosen

variable [p₁.IsFibered] [p₂.IsFibered]

/-- The common-universe Hom-presheaf map obtained from the cleavages selected by the fibredness
instances of the source and target projections. -/
@[stacks 042V "chosen-cleavage heterogeneous Hom-presheaf map"]
noncomputable def map
    (F : CartesianBasedFunctor p₁ p₂) {U : C} (x y : p₁.Fiber U) :=
  Explicit.map F (Functor.Cleavage.ofIsFibered p₁)
    (Functor.Cleavage.ofIsFibered p₂) x y

namespace map

/-- A component of the selected-cleavage common-universe Hom-presheaf map is the corresponding
explicit-cleavage component. -/
@[simp, stacks 042V "component of selected-cleavage Hom-presheaf map"]
theorem app
    (F : CartesianBasedFunctor p₁ p₂) {U : C}
    (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ) :
    (map F x y).app W =
      (Explicit.map F (Functor.Cleavage.ofIsFibered p₁)
        (Functor.Cleavage.ofIsFibered p₂) x y).app W := rfl

/-- Pointwise formula for the selected-cleavage common-universe Hom-presheaf map. -/
@[simp, stacks 042V "pointwise selected-cleavage Hom-presheaf map"]
theorem app.apply
    (F : CartesianBasedFunctor p₁ p₂) {U : C}
    (x y : p₁.Fiber U) (W : (Over U)ᵒᵖ)
    (δ : (((Functor.fiberPseudofunctor p₁).presheafHom x y) ⋙
      (uliftFunctor.{max vS₁ vS₂, vS₁} :
        Type vS₁ ⥤ Type (max vS₁ vS₂))).obj W) :
    (map F x y).app W δ = ULift.up (
      (CartesianBasedFunctor.Reindex.mapIso F
        (Functor.Cleavage.ofIsFibered p₁) (Functor.Cleavage.ofIsFibered p₂)
        W.unop.hom x).hom ≫
      (F.fiberFunctor W.unop.left).map δ.down ≫
      (CartesianBasedFunctor.Reindex.mapIso F
        (Functor.Cleavage.ofIsFibered p₁) (Functor.Cleavage.ofIsFibered p₂)
        W.unop.hom y).inv) := rfl

/-- Fiberwise full faithfulness makes every selected-cleavage common-universe Hom-presheaf map
an isomorphism. -/
@[stacks 042V "fiberwise full faithfulness gives selected Hom-presheaf isomorphisms"]
theorem isIso_of_fiberwiseFullyFaithful
    (F : CartesianBasedFunctor p₁ p₂)
    (hF : ∀ V : C, Nonempty (F.fiberFunctor V).FullyFaithful)
    {U : C} (x y : p₁.Fiber U) :
    IsIso (map F x y) := Explicit.map.isIso_of_fiberwiseFullyFaithful F
    (Functor.Cleavage.ofIsFibered p₁) (Functor.Cleavage.ofIsFibered p₂) hF x y

/-- A cartesian based functor is fully faithful exactly when all canonical common-universe
Hom-presheaf maps formed using the selected cleavages are isomorphisms. -/
@[stacks 04WQ "heterogeneous full faithfulness via canonical Hom-presheaf maps"]
theorem fullyFaithful_iff_isIso (F : CartesianBasedFunctor p₁ p₂) :
    Nonempty F.toFunctor.FullyFaithful ↔
      ∀ {U : C} (x y : p₁.Fiber U), IsIso (map F x y) := Explicit.map.fullyFaithful_iff_isIso F
    (Functor.Cleavage.ofIsFibered p₁) (Functor.Cleavage.ofIsFibered p₂)

/-- An equivalence over the base induces isomorphisms on all selected-cleavage Hom-presheaves
after the minimal common universe lift. -/
@[stacks 02ZA "selected Hom-presheaf invariance under equivalence"]
theorem isIso_of_isEquivalence
    (F : CartesianBasedFunctor p₁ p₂) (hF : F.toBasedFunctor.IsEquivalence)
    {U : C} (x y : p₁.Fiber U) :
    IsIso (map F x y) := Explicit.map.isIso_of_isEquivalence F
    (Functor.Cleavage.ofIsFibered p₁) (Functor.Cleavage.ofIsFibered p₂) hF x y

/-- Canonical common-universe Hom-presheaf maps of an equivalence over the base are available
to typeclass search. -/
@[stacks 02ZA "instance for selected Hom-presheaf equivalences"]
instance isIso
    (F : CartesianBasedFunctor p₁ p₂) [F.toBasedFunctor.IsEquivalence]
    {U : C} (x y : p₁.Fiber U) :
    IsIso (map F x y) := isIso_of_isEquivalence F inferInstance x y

end map

end CartesianBasedFunctor.HomPresheaf.Chosen

end CategoryTheory

/- Axiom audit: the private construction-level component retains the explicit function on lifted
Hom sections. Naturality is proved by unique cartesian factorization and the full-faithfulness
criterion by identity-slice evaluation and vertical-cartesian factorization. No obligation is
filled with `sorryAx`. Neither proof uses
the admitted general reindexing-coherence or fiberwise full-faithfulness criteria. -/
