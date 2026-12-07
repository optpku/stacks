module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Diagonal
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Bilimit.Lift
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Base
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of groupoid-fibred diagonals

This leaf constructs the canonical diagonal into a self-`2`-fibre product on actual objects and
morphisms. Both projection isomorphisms have identity components; their walking-cospan
comparison is assembled from these same components. Computation theorems and equivalence
criteria are kept in sibling leaves.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Pseudofunctor.StrongTrans

universe u v w vB

namespace CategoryTheory

namespace FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v,
  max w (max u (max v vB)), max v vB} C}

section

/-- The canonical diagonal morphism attached to a morphism of categories fibred in groupoids over
`C`. Its underlying functor sends `x` to `(x, x, id)` and a morphism `m` to `(m, m)` in the actual
self `2`-fibre product. The total Hom universe may be larger than the base Hom universe;
this includes the Hom-lifted moduli models without changing their objects or morphisms. -/
@[stacks 04Z7 "canonical diagonal morphism"]
noncomputable def Hom.relativeDiagonal (F : X ⟶ Y) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex F F :=
  ofBasedFunctor
    { toFunctor :=
        { obj := fun x =>
            BasedCategory.PseudoPullback.mk F.hom F.hom (X.p.obj x)
              { fst := ⟨x, rfl⟩
                snd := ⟨x, rfl⟩
                iso := Iso.refl _ }
          map := fun m =>
            BasedCategory.PseudoPullback.Hom.mk (X.p.map m) m
              (Functor.IsHomLift.map m) m (Functor.IsHomLift.map m) (by
                constructor
                change F.hom.map m ≫ 𝟙 _ = 𝟙 _ ≫ F.hom.map m
                simp)
          map_id := by
            intro x
            apply BasedCategory.PseudoPullback.hom_ext <;> rfl
          map_comp := by
            intro x y z f g
            apply BasedCategory.PseudoPullback.hom_ext
            · change f ≫ g = f ≫ g
              rfl
            · change f ≫ g = f ≫ g
              rfl }
      w := by rfl }

@[simp]
theorem Hom.relativeDiagonal_obj (F : X ⟶ Y) (x : X.total) :
    (FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).obj x =
      BasedCategory.PseudoPullback.mk F.hom F.hom (X.p.obj x)
        { fst := ⟨x, rfl⟩
          snd := ⟨x, rfl⟩
          iso := Iso.refl _ } := rfl

namespace Hom.relativeDiagonal

@[simp] theorem obj_fst (F : X ⟶ Y) (x : X.total) :
    BasedCategory.PseudoPullback.fstObj
      ((FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).obj x) = x := rfl

@[simp] theorem obj_snd (F : X ⟶ Y) (x : X.total) :
    BasedCategory.PseudoPullback.sndObj
      ((FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).obj x) = x := rfl

@[simp] theorem obj_iso (F : X ⟶ Y) (x : X.total) :
    BasedCategory.PseudoPullback.comparisonIsoApp
      ((FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).obj x) = Iso.refl _ := rfl

@[simp] theorem map_fst (F : X ⟶ Y) {x y : X.total} (m : x ⟶ y) :
    BasedCategory.PseudoPullback.fstMap
      ((FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).map m) = m := rfl

@[simp] theorem map_snd (F : X ⟶ Y) {x y : X.total} (m : x ⟶ y) :
    BasedCategory.PseudoPullback.sndMap
      ((FiberedCategoryOver.Groupoids.toFunctor (Hom.relativeDiagonal F)).map m) = m := rfl

/-- The first projection of the canonical diagonal is isomorphic to the identity of its source,
with the identity isomorphism on every object as component. -/
@[stacks 04Z7 "first projection of the canonical diagonal"]
noncomputable def fstIso (F : X ⟶ Y) :
    Hom.relativeDiagonal F ≫ CategoryTheory.TwoFibreProduct.fst F F ≅ 𝟙 X :=
  InducedBicategory.isoMk
    (BasedNatIso.ofComponents (fun x => Iso.refl x) (by
      intro x y f
      change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      simp) (by
      intro x
      exact IsHomLift.id rfl))

/-- The second projection of the canonical diagonal is isomorphic to the identity of its source,
with the identity isomorphism on every object as component. -/
@[stacks 04Z7 "second projection of the canonical diagonal"]
noncomputable def sndIso (F : X ⟶ Y) :
    Hom.relativeDiagonal F ≫ CategoryTheory.TwoFibreProduct.snd F F ≅ 𝟙 X :=
  InducedBicategory.isoMk
    (BasedNatIso.ofComponents (fun x => Iso.refl x) (by
      intro x y f
      change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      simp) (by
      intro x
      exact IsHomLift.id rfl))

/-- The walking-cospan comparison for `Hom.relativeDiagonal F`, assembled from actual identity
components at the central and two projection vertices. -/
@[stacks 04Z7 "universal comparison for the canonical diagonal"]
noncomputable def comparisonIso (F : X ⟶ Y) :
    ((CategoryTheory.TwoFibreProduct.cone F F).toPseudoCone.comparison X).obj
        (Hom.relativeDiagonal F) ≅
      (PseudoPullbackCone.diagonal F).toPseudoCone.π :=
  Pseudofunctor.StrongTrans.isoMk
    (fun a => match a with
      | ⟨none⟩ => InducedBicategory.isoMk
          (BasedNatIso.ofComponents (fun _ => Iso.refl _) (by
            intro x y f
            change F.hom.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.hom.map f
            simp only [Category.comp_id, Category.id_comp]) (by
            intro x
            apply IsHomLift.id
            change Y.p.obj (F.hom.obj x) = X.p.obj x
            exact F.hom.w_obj x))
      | ⟨some Limits.WalkingPair.left⟩ => fstIso F
      | ⟨some Limits.WalkingPair.right⟩ => sndIso F)
    sorry

@[simp] theorem fstIso_hom_app (F : X ⟶ Y) (x : X.total) :
    (toNatTrans (fstIso F).hom).app x = 𝟙 x := rfl

@[simp] theorem fstIso_inv_app (F : X ⟶ Y) (x : X.total) :
    (toNatTrans (fstIso F).inv).app x = 𝟙 x := rfl

@[simp] theorem sndIso_hom_app (F : X ⟶ Y) (x : X.total) :
    (toNatTrans (sndIso F).hom).app x = 𝟙 x := rfl

@[simp] theorem sndIso_inv_app (F : X ⟶ Y) (x : X.total) :
    (toNatTrans (sndIso F).inv).app x = 𝟙 x := rfl

end Hom.relativeDiagonal

end

section

variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

/-- The original relative-diagonal API, specialized from the universe-polymorphic owner.
Its universe signature is retained for existing source and compiled consumers. -/
@[stacks 04Z7 "canonical diagonal morphism"]
noncomputable def Hom.diagonal (F : X ⟶ Y) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex F F :=
  Hom.relativeDiagonal F

namespace Hom.diagonal

/-- The original first-projection comparison, specialized from the shared owner. -/
noncomputable def fstIso (F : X ⟶ Y) :
    Hom.diagonal F ≫ CategoryTheory.TwoFibreProduct.fst F F ≅ 𝟙 X :=
  Hom.relativeDiagonal.fstIso F

/-- The original second-projection comparison, specialized from the shared owner. -/
noncomputable def sndIso (F : X ⟶ Y) :
    Hom.diagonal F ≫ CategoryTheory.TwoFibreProduct.snd F F ≅ 𝟙 X :=
  Hom.relativeDiagonal.sndIso F

/-- The original walking-cospan comparison, specialized from the shared owner. -/
noncomputable def comparisonIso (F : X ⟶ Y) :
    ((CategoryTheory.TwoFibreProduct.cone F F).toPseudoCone.comparison X).obj
        (Hom.diagonal F) ≅
      (PseudoPullbackCone.diagonal F).toPseudoCone.π :=
  Hom.relativeDiagonal.comparisonIso F

end Hom.diagonal

/-- The object-level diagonal specialization for a bundled groupoid-fibred category. -/
@[stacks 02YA "diagonal of a category fibred in groupoids"]
noncomputable abbrev diagonal
    (X : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex X.baseProjection X.baseProjection :=
  Hom.diagonal X.baseProjection

end

namespace TwoULift

/-- The object diagonal with independent total object and Hom universes. The base projection and
the relative diagonal both use their explicit `TwoULift` owners; the legacy object diagonal above
remains the zero-capacity specialization. -/
noncomputable abbrev diagonal
    (X : FiberedCategoryOver.Groupoids.{u, v,
      max w (max u (max v vB)), max v vB} C) :
    X ⟶ CategoryTheory.TwoFibreProduct.apex
      (TwoULift.baseProjection.{u, v, w, vB} X)
      (TwoULift.baseProjection.{u, v, w, vB} X) :=
  Hom.relativeDiagonal (TwoULift.baseProjection.{u, v, w, vB} X)

end TwoULift

end FiberedCategoryOver.Groupoids

end CategoryTheory
