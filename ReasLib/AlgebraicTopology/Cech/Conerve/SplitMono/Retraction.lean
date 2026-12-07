module

public import ReasLib.AlgebraicTopology.Cech.Conerve.Coprojection
public import ReasLib.AlgebraicTopology.Cech.Conerve.Opposite.Iso
public import Mathlib.AlgebraicTopology.CechNerve
public import ReasLib.AlgebraicTopology.Cech.Nerve.SplitEpi.Section
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Retractions of split Čech conerves

This module owns the functorial Čech-conerve retract associated to a bundled split
monomorphism.  An explicit retraction and its identity enter this API through `SplitMono.mk`.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [(Arrow.mk f).HasCechConerve]

namespace SplitMono

namespace cechConerve

namespace retractionEndomorphism

/-- The chosen retraction square commutes with the split monomorphism. -/
@[stacks 019Z "split Čech-conerve retraction square"]
theorem arrowHom.w (r : SplitMono f) :
    𝟙 X ≫ f = f ≫ (r.retraction ≫ f) := by
  rw [Category.id_comp, ← Category.assoc, r.id, Category.id_comp]

/-- The arrow endomorphism induced by the chosen retraction of a split monomorphism. -/
@[stacks 019Z "split Čech-conerve retraction arrow endomorphism"]
def arrowHom (r : SplitMono f) :
    Arrow.mk f ⟶ Arrow.mk f :=
  Arrow.homMk (𝟙 X) (r.retraction ≫ f) (arrowHom.w r)

/-- The Čech-conerve endomorphism induced by a chosen retraction of a split monomorphism. -/
@[stacks 019Z "split Čech-conerve retraction endomorphism"]
def map (r : SplitMono f) :
    (Arrow.mk f).cechConerve ⟶ (Arrow.mk f).cechConerve :=
  Arrow.mapCechConerve (arrowHom r)

namespace map

/-- The retraction-induced endomorphism acts on every Cech-conerve vertex through the
idempotent `r.retraction ≫ f`. -/
@[reassoc (attr := simp), stacks 019Z "split Cech-conerve endomorphism on vertices"]
theorem app_ι (r : SplitMono f) (n : SimplexCategory) (i : Fin (n.len + 1)) :
    Arrow.cechConerve.ι (Arrow.mk f) n i ≫
        (retractionEndomorphism.map r).app n =
      (r.retraction ≫ f) ≫ Arrow.cechConerve.ι (Arrow.mk f) n i := by
  apply WidePushout.ι_desc

end map

end retractionEndomorphism

namespace retraction

/-- The degreewise retraction from the Čech conerve to the source of a split monomorphism. -/
@[stacks 019Z "degreewise split Čech-conerve retraction"]
def app (r : SplitMono f) (n : SimplexCategory) :
    ((Arrow.mk f).cechConerve.obj n) ⟶ X :=
  Arrow.cechConerve.desc (Arrow.mk f) n (𝟙 X)
    (fun _ : Fin (n.len + 1) ↦ r.retraction) (fun _ ↦ r.id)

/-- The degreewise retraction sends each Cech-conerve vertex coprojection to the chosen
retraction. -/
@[reassoc (attr := simp), stacks 019Z "split Cech-conerve retraction on vertices"]
theorem app_ι (r : SplitMono f) (n : SimplexCategory) (i : Fin (n.len + 1)) :
    Arrow.cechConerve.ι (Arrow.mk f) n i ≫ app r n = r.retraction := by
  apply WidePushout.ι_desc

/-- The degreewise retraction sends the Cech-conerve head coprojection to the identity. -/
@[reassoc (attr := simp), stacks 019Z "split Cech-conerve retraction on the head"]
theorem app_head (r : SplitMono f) (n : SimplexCategory) :
    Arrow.cechConerve.head (Arrow.mk f) n ≫ app r n = 𝟙 X := by
  apply WidePushout.head_desc

/-- The degreewise retractions of a split monomorphism commute with simplex operators. -/
@[stacks 019Z "split Čech-conerve retraction naturality"]
theorem naturality (r : SplitMono f)
    {n m : SimplexCategory} (α : n ⟶ m) :
    ((Arrow.mk f).cechConerve).map α ≫ app r m =
      app r n ≫ ((CosimplicialObject.const C).obj X).map α := by
  apply WidePushout.hom_ext
  · intro i
    simp only [Arrow.cechConerve_map, Arrow.cechConerve.ι,
      app, Arrow.cechConerve.desc, Category.assoc,
      WidePushout.ι_desc_assoc, WidePushout.ι_desc, Category.comp_id,
      CosimplicialObject.const, Functor.const_obj_map]
  · simp only [Arrow.cechConerve_map, app, Arrow.cechConerve.desc,
      Category.assoc, WidePushout.head_desc_assoc, WidePushout.head_desc,
      Category.comp_id, CosimplicialObject.const, Functor.const_obj_map]

/-- The Čech conerve of a split monomorphism retracts to the constant cosimplicial object on its
source. -/
@[stacks 019Z "split Čech-conerve retraction"]
def hom (r : SplitMono f) :
    (Arrow.mk f).cechConerve ⟶ (CosimplicialObject.const C).obj X :=
  { app := app r
    naturality := fun _ _ α ↦ naturality r α }

namespace hom

/-- The components of the Cech-conerve retraction natural transformation are the degreewise
descent maps. -/
@[simp, stacks 019Z "split Cech-conerve retraction component"]
theorem app (r : SplitMono f) (n : SimplexCategory) :
    (retraction.hom r).app n = retraction.app r n := by
  rfl

end hom

/-- The Čech-conerve retraction is compatible with its coaugmentation and the constant
coaugmentation. -/
@[stacks 019Z "split Čech-conerve retraction coaugmentation compatibility"]
theorem augmented.w (r : SplitMono f) :
    (CosimplicialObject.const C).map (𝟙 X) ≫
        ((CosimplicialObject.Augmented.const).obj X).hom =
      (Arrow.mk f).augmentedCechConerve.hom ≫ hom r := by
  apply NatTrans.ext
  funext n
  change 𝟙 X ≫ 𝟙 X = Arrow.cechConerve.head (Arrow.mk f) n ≫ app r n
  rw [app_head, Category.id_comp]

/-- The augmented Čech-conerve retraction associated to a chosen split monomorphism. -/
@[stacks 019Z "augmented split Čech-conerve retraction"]
def augmented (r : SplitMono f) :
    (Arrow.mk f).augmentedCechConerve ⟶ (CosimplicialObject.Augmented.const).obj X where
  left := 𝟙 X
  right := hom r
  w := augmented.w r

end retraction

namespace coaugmentation

/-- The Čech-conerve coaugmentation is a right inverse to the retraction of a split
monomorphism. -/
@[reassoc (attr := simp), stacks 019Z "split Čech-conerve coaugmentation retraction"]
theorem comp_retraction (r : SplitMono f) :
    (Arrow.mk f).augmentedCechConerve.hom ≫ retraction.hom r =
      𝟙 ((CosimplicialObject.const C).obj X) := by
  apply NatTrans.ext
  funext n
  exact retraction.app_head r n

end coaugmentation

namespace retraction

/-- Composing the Čech-conerve retraction with its coaugmentation yields the retraction-induced
endomorphism of the chosen split monomorphism. -/
@[reassoc (attr := simp), stacks 019Z "split Čech-conerve retraction identity"]
theorem comp_coaugmentation (r : SplitMono f) :
    hom r ≫ (Arrow.mk f).augmentedCechConerve.hom =
      retractionEndomorphism.map r := by
  apply NatTrans.ext
  funext n
  apply WidePushout.hom_ext
  · intro i
    change Arrow.cechConerve.ι (Arrow.mk f) n i ≫
        (app r n ≫ Arrow.cechConerve.head (Arrow.mk f) n) =
        Arrow.cechConerve.ι (Arrow.mk f) n i ≫
          (retractionEndomorphism.map r).app n
    rw [← Category.assoc, app_ι]
    rw [show Arrow.cechConerve.head (Arrow.mk f) n =
        f ≫ Arrow.cechConerve.ι (Arrow.mk f) n i from
      (WidePushout.arrow_ι _ i).symm]
    simpa only [Category.assoc, Arrow.cechConerve.ι] using
      (retractionEndomorphism.map.app_ι r n i).symm
  · change Arrow.cechConerve.head (Arrow.mk f) n ≫
        (app r n ≫ Arrow.cechConerve.head (Arrow.mk f) n) =
        Arrow.cechConerve.head (Arrow.mk f) n ≫
          (retractionEndomorphism.map r).app n
    rw [← Category.assoc, app_head]
    symm
    apply WidePushout.head_desc

/-- The conerve retraction is the opposite of the canonical section on the opposite arrow,
transported across the natural Čech comparison. -/
@[stacks 019Z "split Cech-conerve retraction opposite-section bridge"]
theorem hom_eq_opposite (r : SplitMono f) :
    hom r =
      (Arrow.cechConerve.opposite.iso f).hom ≫
        NatTrans.unop
          (SplitEpi.cechNerve.sectionMap.hom (f := f.op) r.op) := by
  apply NatTrans.ext
  funext n
  apply WidePushout.hom_ext
  · intro i
    change Arrow.cechConerve.ι (Arrow.mk f) n i ≫ app r n =
      Arrow.cechConerve.ι (Arrow.mk f) n i ≫
        (Arrow.cechConerve.opposite.component.hom f n ≫
          (SplitEpi.cechNerve.sectionMap.app r.op (Opposite.op n)).unop)
    rw [app_ι]
    simp only [Arrow.cechConerve.ι, Arrow.cechConerve.opposite.component.hom,
      Arrow.cechConerve.desc, WidePushout.ι_desc_assoc]
    rw [← CategoryTheory.unop_comp]
    change r.retraction =
      (SplitEpi.cechNerve.sectionMap.app r.op (Opposite.op n) ≫
        Arrow.cechNerve.π (Arrow.mk f.op) (Opposite.op n) i).unop
    simp only [SplitEpi.cechNerve.sectionMap.app, Arrow.cechNerve.lift,
      Arrow.cechNerve.π, WidePullback.lift_π]
    rfl
  · change Arrow.cechConerve.head (Arrow.mk f) n ≫ app r n =
      Arrow.cechConerve.head (Arrow.mk f) n ≫
        (Arrow.cechConerve.opposite.component.hom f n ≫
          (SplitEpi.cechNerve.sectionMap.app r.op (Opposite.op n)).unop)
    rw [app_head]
    simp only [Arrow.cechConerve.head, Arrow.cechConerve.opposite.component.hom,
      Arrow.cechConerve.desc, WidePushout.head_desc_assoc]
    rw [← CategoryTheory.unop_comp]
    change 𝟙 X =
      (SplitEpi.cechNerve.sectionMap.app r.op (Opposite.op n) ≫
        Arrow.cechNerve.base (Arrow.mk f.op) (Opposite.op n)).unop
    simp only [SplitEpi.cechNerve.sectionMap.app, Arrow.cechNerve.lift,
      Arrow.cechNerve.base, WidePullback.lift_base]
    rfl

end retraction

end cechConerve

end SplitMono

end CategoryTheory
