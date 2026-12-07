module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Category

/-!
# Degreewise isomorphisms of cohomological delta functors

An isomorphism of cohomological delta functors evaluates to an isomorphism of ordinary functors
in every degree. This file owns that projection, so geometric clients do not rebuild its inverse
laws from the category structure.
-/

@[expose] public section

noncomputable section

universe vA vB uA uB

namespace CategoryTheory.CohomologicalDeltaFunctor

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]
variable {F G : CohomologicalDeltaFunctor A B}

/-- Evaluation in degree `n` uses the existing delta-functor morphism components. -/
def evaluation (n : ℕ) : CohomologicalDeltaFunctor A B ⥤ (A ⥤ B) where
  obj F := (F.F n).obj
  map τ := τ.app n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem evaluation_obj (n : ℕ) (F : CohomologicalDeltaFunctor A B) :
    (evaluation n).obj F = (F.F n).obj := rfl

@[simp] theorem evaluation_map (n : ℕ) (τ : F ⟶ G) :
    (evaluation n).map τ = τ.app n := rfl

namespace Iso

/-- The degree-`n` forward and inverse components of a delta-functor isomorphism compose to the
identity on the source functor. -/
theorem app_hom_inv_id (e : F ≅ G) (n : ℕ) :
    e.hom.app n ≫ e.inv.app n = 𝟙 (F.F n).obj :=
  congrArg (fun τ : Hom F F => τ.app n) e.hom_inv_id

/-- The degree-`n` inverse and forward components of a delta-functor isomorphism compose to the
identity on the target functor. -/
theorem app_inv_hom_id (e : F ≅ G) (n : ℕ) :
    e.inv.app n ≫ e.hom.app n = 𝟙 (G.F n).obj :=
  congrArg (fun τ : Hom G G => τ.app n) e.inv_hom_id

/-- Evaluation of an isomorphism of cohomological delta functors in degree `n`. -/
noncomputable def app (e : F ≅ G) (n : ℕ) : (F.F n).obj ≅ (G.F n).obj :=
  (evaluation n).mapIso e

/-- The forward map of the degreewise isomorphism is the corresponding delta-functor component. -/
@[simp]
theorem app_hom (e : F ≅ G) (n : ℕ) :
    (app e n).hom = e.hom.app n := rfl

/-- The inverse map of the degreewise isomorphism is the corresponding delta-functor component. -/
@[simp]
theorem app_inv (e : F ≅ G) (n : ℕ) :
    (app e n).inv = e.inv.app n := rfl

/-- The legacy projection is exactly functorial evaluation of the categorical comparison. -/
theorem app_eq_mapIso (e : F ≅ G) (n : ℕ) :
    app e n = (evaluation n).mapIso e := rfl

end Iso

end CategoryTheory.CohomologicalDeltaFunctor
