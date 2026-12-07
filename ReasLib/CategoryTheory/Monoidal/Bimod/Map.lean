module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting bimodules along monoidal functors

A lax monoidal functor transports monoid objects and their bimodules.  This is the bimodule
counterpart of Mathlib's `Functor.mapMon`; it is the common owner for change-of-base constructions
on graded modules, complexes, and sheaves of modules.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.LaxMonoidal]

/-- The image of an `(A,B)`-bimodule under a lax monoidal functor. -/
@[stacks 0FSA "monoidal transport of a bimodule"]
noncomputable def mapBimodObj {A B : Mon C} (M : Bimod A B) :
    Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  X := F.obj M.X
  actLeft := LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft
  actRight := LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight
  one_actLeft := by
    change ((LaxMonoidal.ε F ≫ F.map _) ▷ F.obj M.X) ≫
      LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft = (λ_ (F.obj M.X)).hom
    simp [← F.map_comp]
  left_assoc := by
    change ((LaxMonoidal.μ F A.X A.X ≫ F.map _) ▷ F.obj M.X) ≫
      LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft =
        (α_ (F.obj A.X) (F.obj A.X) (F.obj M.X)).hom ≫
          F.obj A.X ◁ (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft
    simp only [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc]
    rw [← F.map_comp, M.left_assoc]
    simp [F.map_comp]
  actRight_one := by
    change (F.obj M.X ◁ (LaxMonoidal.ε F ≫ F.map _)) ≫
      LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight = (ρ_ (F.obj M.X)).hom
    simp [← F.map_comp]
  right_assoc := by
    change (F.obj M.X ◁ (LaxMonoidal.μ F B.X B.X ≫ F.map _)) ≫
      LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
        (α_ (F.obj M.X) (F.obj B.X) (F.obj B.X)).inv ≫
          (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ▷ F.obj B.X ≫
          LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      LaxMonoidal.μ_natural_right_assoc, LaxMonoidal.μ_natural_left_assoc]
    rw [← F.map_comp, M.right_assoc]
    simp [F.map_comp]
  middle_assoc := by
    change ((LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ▷ F.obj B.X) ≫
      LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight =
        (α_ (F.obj A.X) (F.obj M.X) (F.obj B.X)).hom ≫
          F.obj A.X ◁ (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫
          LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      LaxMonoidal.μ_natural_left_assoc, LaxMonoidal.μ_natural_right_assoc]
    rw [← F.map_comp, M.middle_assoc]
    simp [F.map_comp]

/-- The image of a bimodule morphism under a lax monoidal functor. -/
noncomputable def mapBimodMap {A B : Mon C} {M N : Bimod A B} (f : M ⟶ N) :
    mapBimodObj F M ⟶ mapBimodObj F N where
  hom := F.map f.hom
  left_act_hom := by
    change (LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft) ≫ F.map f.hom =
      (F.obj A.X ◁ F.map f.hom) ≫ LaxMonoidal.μ F A.X N.X ≫ F.map N.actLeft
    rw [Category.assoc, ← F.map_comp, f.left_act_hom, F.map_comp,
      LaxMonoidal.μ_natural_right_assoc]
  right_act_hom := by
    change (LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight) ≫ F.map f.hom =
      (F.map f.hom ▷ F.obj B.X) ≫ LaxMonoidal.μ F N.X B.X ≫ F.map N.actRight
    rw [Category.assoc, ← F.map_comp, f.right_act_hom, F.map_comp,
      LaxMonoidal.μ_natural_left_assoc]

/-- A lax monoidal functor transports bimodules over a fixed pair of monoid objects. -/
@[stacks 0FSA "monoidal transport of bimodule categories"]
noncomputable def mapBimod (A B : Mon C) :
    Bimod A B ⥤ Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  obj := mapBimodObj F
  map := mapBimodMap F
  map_id := by
    intro M
    apply Bimod.hom_ext
    exact F.map_id M.X
  map_comp := by
    intro M N P f g
    apply Bimod.hom_ext
    exact F.map_comp f.hom g.hom

/-- Transporting a bimodule applies the underlying functor to its carrier. -/
@[simp]
theorem mapBimodObj_X {A B : Mon C} (M : Bimod A B) :
    (mapBimodObj F M).X = F.obj M.X := rfl

/-- The transported left action is obtained from the lax tensorator and the original action. -/
@[simp]
theorem mapBimodObj_actLeft {A B : Mon C} (M : Bimod A B) :
    (mapBimodObj F M).actLeft =
      LaxMonoidal.μ F A.X M.X ≫ F.map M.actLeft := rfl

/-- The transported right action is obtained from the lax tensorator and the original action. -/
@[simp]
theorem mapBimodObj_actRight {A B : Mon C} (M : Bimod A B) :
    (mapBimodObj F M).actRight =
      LaxMonoidal.μ F M.X B.X ≫ F.map M.actRight := rfl

/-- Transport of a bimodule morphism applies the underlying functor to its carrier map. -/
@[simp]
theorem mapBimodMap_hom {A B : Mon C} {M N : Bimod A B} (f : M ⟶ N) :
    (mapBimodMap F f).hom = F.map f.hom := rfl

/-- Evaluating `mapBimod` uses the explicit transported bimodule object. -/
@[simp]
theorem mapBimod_obj {A B : Mon C} (M : Bimod A B) :
    (mapBimod F A B).obj M = mapBimodObj F M := rfl

-- The carrier and action maps are explicit, and all bimodule coherence laws are proved.

end CategoryTheory.Functor

end
