module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The presheaf of compatible face families

This file packages compatible face families as a presheaf on the coefficient category and records
its functoriality in the truncated simplicial object.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching

variable {C : Type u} [Category.{v} C]

namespace FaceFamily

variable {n : ℕ} {U V W : SimplicialObject.Truncated C n}

private theorem eq_of_app_eq {T : C} {F G : FaceFamily U T}
    (h : F.app = G.app) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Precomposition along a morphism of test objects, bundled as the morphism used by the
face-family presheaf. -/
@[stacks 0186 "face-family presheaf precomposition map"]
def precompHom (U : SimplicialObject.Truncated C n) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    FaceFamily U X.unop ⟶ FaceFamily U Y.unop :=
  ↾fun F : FaceFamily U X.unop ↦ F.precomp f.unop

/-- The bundled precomposition map associated to an identity is the identity. -/
@[stacks 0186 "face-family presheaf precomposition identity"]
theorem precompHom_id (U : SimplicialObject.Truncated C n) (T : Cᵒᵖ) :
    precompHom U (𝟙 T) = 𝟙 (FaceFamily U T.unop) := by
  apply ConcreteCategory.hom_ext
  intro F
  apply eq_of_app_eq
  funext i
  dsimp [precompHom, FaceFamily.precomp]
  simpa only [unop_id] using (Category.id_comp (F.app i))

/-- Bundled precomposition maps preserve composition. -/
@[stacks 0186 "face-family presheaf precomposition composition"]
theorem precompHom_comp (U : SimplicialObject.Truncated C n)
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    precompHom U (f ≫ g) = precompHom U f ≫ precompHom U g := by
  apply ConcreteCategory.hom_ext
  intro F
  apply eq_of_app_eq
  funext i
  dsimp [precompHom, FaceFamily.precomp]
  simpa only [unop_comp] using (Category.assoc g.unop f.unop (F.app i))

/-- The presheaf of explicit matching face families associated to a truncated simplicial object. -/
@[stacks 0186 "explicit matching face-family presheaf"]
def presheaf (U : SimplicialObject.Truncated C n) : Cᵒᵖ ⥤ Type v where
  obj T := FaceFamily U T.unop
  map f := precompHom U f
  map_id T := precompHom_id U T
  map_comp f g := precompHom_comp U f g

/-- The explicit face-family presheaf evaluates to face families with the given test object. -/
@[simp, stacks 0186 "explicit face-family presheaf object"]
theorem presheaf_obj (U : SimplicialObject.Truncated C n) (T : C) :
    (presheaf U).obj (op T) = FaceFamily U T := by
  have h : (presheaf U).obj (op T) = (presheaf U).obj (op T) := rfl
  exact h.trans (by rfl)

/-- The action of the explicit face-family presheaf is precomposition. -/
@[simp, stacks 0186 "explicit face-family presheaf map"]
theorem presheaf_map (U : SimplicialObject.Truncated C n) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (F : FaceFamily U X.unop) :
    (presheaf U).map f F = F.precomp f.unop := rfl

/-- The component of the face-family presheaf map induced by a truncated simplicial morphism. -/
@[stacks 0186 "explicit matching face-family presheaf-map component"]
def presheafMapApp (α : U ⟶ V) (T : Cᵒᵖ) :
    (presheaf U).obj T ⟶ (presheaf V).obj T :=
  ↾fun F : FaceFamily U T.unop ↦ F.map α

/-- The component functions of a face-family presheaf map are natural in the test object. -/
@[stacks 0186 "explicit matching face-family presheaf-map naturality"]
theorem presheafMapApp.naturality (α : U ⟶ V)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (presheaf U).map f ≫ presheafMapApp α Y =
      presheafMapApp α X ≫ (presheaf V).map f := by
  apply ConcreteCategory.hom_ext
  intro F
  apply eq_of_app_eq
  funext i
  change (f.unop ≫ F.app i) ≫ α.app _ = f.unop ≫ (F.app i ≫ α.app _)
  exact Category.assoc _ _ _

/-- A morphism of truncated simplicial objects induces a natural transformation between their
explicit matching face-family presheaves. -/
@[stacks 0186 "explicit matching face-family presheaf map"]
def presheafMap (α : U ⟶ V) : presheaf U ⟶ presheaf V where
  app := presheafMapApp α
  naturality := fun {X Y} f ↦ presheafMapApp.naturality α (X := X) (Y := Y) f

/-- The natural transformation induced on face-family presheaves acts by coordinatewise mapping. -/
@[simp, stacks 0186 "explicit face-family presheaf-map component"]
theorem presheafMap_app (α : U ⟶ V) (T : Cᵒᵖ) (F : FaceFamily U T.unop) :
    (presheafMap α).app T F = F.map α := rfl

/-- The face-family presheaf map associated to an identity is the identity natural
transformation. -/
@[simp, stacks 0186 "explicit face-family presheaf-map identity"]
theorem presheafMap.id (U : SimplicialObject.Truncated C n) :
    presheafMap (𝟙 U) = 𝟙 (presheaf U) := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro F
  apply eq_of_app_eq
  funext i
  change F.app i ≫ 𝟙 _ = F.app i
  exact Category.comp_id _

/-- Face-family presheaf maps preserve composition. -/
@[simp, stacks 0186 "explicit face-family presheaf-map composition"]
theorem presheafMap.comp (α : U ⟶ V) (β : V ⟶ W) :
    presheafMap (α ≫ β) = presheafMap α ≫ presheafMap β := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro F
  apply eq_of_app_eq
  funext i
  change F.app i ≫ (α.app _ ≫ β.app _) = (F.app i ≫ α.app _) ≫ β.app _
  exact (Category.assoc _ _ _).symm

namespace presheaf

/-- Explicit matching face families form a functor from truncated simplicial objects to
presheaves on the coefficient category. -/
@[stacks 0186 "face-family presheaf functor"]
def functor (level : ℕ) :
    SimplicialObject.Truncated C level ⥤ (Cᵒᵖ ⥤ Type v) where
  obj U := FaceFamily.presheaf U
  map α := FaceFamily.presheafMap α
  map_id U := FaceFamily.presheafMap.id U
  map_comp α β := FaceFamily.presheafMap.comp α β

/-- The face-family presheaf functor sends `U` to its explicit face-family presheaf. -/
@[simp, stacks 0186 "face-family presheaf functor object"]
theorem functor_obj (level : ℕ) (U : SimplicialObject.Truncated C level) :
    (functor (C := C) level).obj U = FaceFamily.presheaf U := rfl

/-- The face-family presheaf functor sends a truncated simplicial map to the coordinatewise
presheaf map. -/
@[simp, stacks 0186 "face-family presheaf functor map"]
theorem functor_map (level : ℕ) {U V : SimplicialObject.Truncated C level} (α : U ⟶ V) :
    (functor (C := C) level).map α = FaceFamily.presheafMap α := rfl

end presheaf

end FaceFamily
end CategoryTheory.SimplicialObject.Truncated.matching
