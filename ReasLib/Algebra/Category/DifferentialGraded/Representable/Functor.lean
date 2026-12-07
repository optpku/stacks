module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Category.DifferentialGraded.Representable
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Enriched representable functors

For an object `x` of an `R`-linear differential graded category, homogeneous
postcomposition makes `y ↦ Hom(x, y)` a DG functor valued in right modules over
`End(x)`.  This is the reusable internal-Hom owner used by tensor-Hom adjunctions.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

open scoped DifferentialGradedCategory

/-- Evaluation of degree transport for a family of module objects. -/
private theorem representable_castLinearMap_apply (M : ℤ → ModuleCat.{w} R)
    {N : ModuleCat.{w} R} {a b : ℤ} (h : a = b)
    (f : N →ₗ[R] M a) (t : N) :
    ModuleCat.castLinearMap (congrArg M h) f t =
      castHom (β := fun n ↦ (M n : Type w)) h (f t) := by
  cases h
  rfl

/-- Homogeneous postcomposition applied to a representable homogeneous morphism. -/
def representableGradedMapValue (x : C) {y z : C} {j : ℤ}
    (g : y ⟶[j] z) (p : ℤ) (f : homComponent x y p) :
    homComponent x z (p + j) :=
  D.comp g f

/-- Homogeneous postcomposition as a graded morphism between representable right DG modules. -/
def representableGradedMap (x : C) {y z : C} {j : ℤ} (g : y ⟶[j] z) :
    DifferentialGradedModule.GradedHom (endomorphismDGA x)
      (representableModule x y) (representableModule x z) j :=
  ⟨fun p ↦
      { toFun := representableGradedMapValue x g p
        map_add' := by
          intro f h
          exact D.comp_add_right g f h
        map_smul' := by
          intro r f
          exact D.comp_smul_right r g f },
    by
      intro p q f a
      change D.comp g (castHom (Int.add_comm q p) (D.comp f a)) =
        cast (congrArg (fun t : ℤ ↦ (homComponent x z t : Type w))
          (DifferentialGradedModule.gradedHom_smul_index p q j))
          (castHom (β := fun n : ℤ ↦ x ⟶[n] z)
            (Int.add_comm q (p + j)) (D.comp (D.comp g f) a))
      rw [cast_eq_castHom, ← comp_castHom_right, castHom_trans]
      rw [← D.comp_assoc, castHom_trans]
      all_goals first | rfl | omega⟩

/-- The enriched representable internal-Hom functor based at `x`, valued in right DG modules
over the endomorphism DGA `endomorphismDGA x`. -/
@[stacks 09LY "DG representable internal Hom functor"]
def representableDgFunctor (x : C) :
    DgFunctor R C
      (DifferentialGradedModule.{u, w} (endomorphismDGA x)) where
  obj y := representableModule x y
  map := representableGradedMap x
  map_add := by
    intro y z j g h
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro f
    exact D.comp_add_left g h f
  map_smul := by
    intro y z j r g
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro f
    exact D.comp_smul_left r g f
  map_d := by
    intro y z j g
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro f
    change D.comp (D.d j g) f =
      (ModuleCat.castLinearMap
        (congrArg (representableModule x z).X
          (DifferentialGradedModule.gradedHom_differential_left_index p j))
        (((representableModule x z).d (p + j)).comp ((representableGradedMap x g) p)) -
        (j.negOnePow : R) • ModuleCat.castLinearMap
          (congrArg (representableModule x z).X
            (DifferentialGradedModule.gradedHom_differential_right_index p j))
          (((representableGradedMap x g) (p + 1)).comp ((representableModule x y).d p))) f
    simp only [LinearMap.sub_apply, LinearMap.smul_apply]
    erw [representable_castLinearMap_apply, representable_castLinearMap_apply]
    change D.comp (D.d j g) f =
      castHom (β := fun n : ℤ ↦ x ⟶[n] z) (DifferentialGradedModule.gradedHom_differential_left_index p j)
        (D.d (p + j) (D.comp g f)) -
      (j.negOnePow : R) •
        castHom (β := fun n : ℤ ↦ x ⟶[n] z) (DifferentialGradedModule.gradedHom_differential_right_index p j)
          (D.comp g (D.d p f))
    rw [D.d_comp, castHom_add, castHom_smul, castHom_trans]
    simp only [castHom_trans, castHom_rfl]
    exact (add_sub_cancel_right _ _).symm
  map_id := by
    intro y
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro f
    change D.comp (D.id y) f =
      ModuleCat.castLinearMap
        (congrArg (representableModule x y).X (add_zero p).symm) LinearMap.id f
    rw [representable_castLinearMap_apply]
    change D.comp (D.id y) f = castHom (β := fun n : ℤ ↦ x ⟶[n] y) (add_zero p).symm f
    simpa only [castHom_symm_castHom] using
      congrArg (castHom (β := fun n : ℤ ↦ x ⟶[n] y) (add_zero p).symm)
        (D.id_comp_hom f)
  map_comp := by
    intro y z t i j g f
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro h
    change D.comp (D.comp g f) h =
      ModuleCat.castLinearMap
        (congrArg (representableModule x t).X
          (DifferentialGradedModule.gradedHom_comp_index p i j))
        (((representableGradedMap x g) (p + i)).comp
          ((representableGradedMap x f) p)) h
    rw [representable_castLinearMap_apply]
    exact (D.comp_assoc g f h).symm

/-- The enriched representable functor sends `y` to the explicit module `Hom(x, y)`. -/
@[simp]
theorem representableDgFunctor_obj (x y : C) :
    (representableDgFunctor x).obj y = representableModule x y := rfl

/-- The homogeneous map of the enriched representable functor is postcomposition. -/
@[simp]
theorem representableDgFunctor_map (x : C) {y z : C} {j : ℤ} (g : y ⟶[j] z) :
    (representableDgFunctor x).map g = representableGradedMap x g := rfl

/-- On closed degree-zero categories, the enriched representable functor is the ordinary
representable functor followed by the canonical closed presentation of DG modules. -/
theorem representableDgFunctor_mapComp (x : C) :
    (representableDgFunctor x).mapComp =
      representableFunctor x ⋙
        DifferentialGradedModule.toComp (endomorphismDGA x) := by
  change CategoryTheory.Functor.mk _ _ _ _ = CategoryTheory.Functor.mk _ _ _ _
  congr 1
  funext y z f
  apply Subtype.ext
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro h
  change D.comp f.val h =
    ModuleCat.castLinearMap (congrArg (representableModule x z.obj).X (add_zero p).symm)
      ((representableMap x f).hom p) h
  rw [representable_castLinearMap_apply]
  change D.comp f.val h =
    castHom (β := fun n : ℤ ↦ x ⟶[n] z.obj) (add_zero p).symm
      (castHom (β := fun n : ℤ ↦ x ⟶[n] z.obj) (add_zero p) (D.comp f.val h))
  rw [castHom_symm_castHom]

/-- On homotopy categories, the enriched representable functor still sends `y` to
`Hom(x, y)` with its right `endomorphismDGA x`-module structure. -/
@[simp]
theorem representableDgFunctor_mapK_obj (x : C) (y : K R C) :
    (representableDgFunctor x).mapK.obj y =
      (⟨representableModule x y.obj⟩ :
        K R (DifferentialGradedModule.{u, w} (endomorphismDGA x))) := by
  rfl

/-- On a represented homotopy class, the enriched representable functor is represented by
homogeneous postcomposition. -/
@[simp]
theorem representableDgFunctor_mapK_map {x y z : C} (f : CompHom y z) :
    (representableDgFunctor x).mapK.map f.toHomotopyClass =
      (DgFunctor.mapCompHom (representableDgFunctor x) f).toHomotopyClass := by
  exact DgFunctor.mapK_map_toHomotopyClass (representableDgFunctor x) f

end DifferentialGradedCategory
