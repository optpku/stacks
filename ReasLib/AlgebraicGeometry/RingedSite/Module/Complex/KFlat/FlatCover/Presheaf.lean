module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# An explicit free presheaf covering a module presheaf

The coefficient sheaf stays in universe `w`. The module universe is chosen to be
`max u v w z`, so that it contains the objects, arrows, coefficients and sections.
No smallness, sheafification, or global generation hypothesis is needed.
At `V` the basis consists of all triples `(U, s, V ⟶ U)`.
This is the presheaf construction in Stacks, Tags 03EV and 03EW.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite

universe u v w z

namespace SheafOfModules.RingedSite.ExplicitFreePresheaf

private theorem hom_apply_zero {R : Type w} [Ring R] {A B : ModuleCat.{z} R}
    (f : A ⟶ B) : f 0 = 0 := f.hom.map_zero

private theorem hom_apply_add {R : Type w} [Ring R] {A B : ModuleCat.{z} R}
    (f : A ⟶ B) (x y : A) : f (x + y) = f x + f y := f.hom.map_add x y

attribute [local simp] hom_apply_zero hom_apply_add

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J CommRingCat.{w})

/-- The native coefficient presheaf; no universe change is applied to the rings. -/
abbrev coefficients : Cᵒᵖ ⥤ RingCat.{w} := O.obj ⋙ forget₂ CommRingCat RingCat

variable (M : PresheafOfModules.{max u v w z} (coefficients O))

/-- All local sections, together with an arrow along which to restrict them. -/
abbrev Index (V : Cᵒᵖ) := Σ U : C, (M.obj (op U)) × (V.unop ⟶ U)

/-- Finite formal linear combinations, over the original ring of sections. -/
abbrev sections (V : Cᵒᵖ) := Index O M V →₀ (coefficients O).obj V

/-- The free module at an object. The large universe comes from the basis,
not from replacing the coefficient ring or its regular module. -/
noncomputable def obj (V : Cᵒᵖ) : ModuleCat.{max u v w z} ((coefficients O).obj V) :=
  ModuleCat.of _ (sections O M V)

/-- Precomposition of the arrow labelling a basis element. -/
def indexMap {V W : Cᵒᵖ} (f : V ⟶ W) (i : Index O M V) : Index O M W :=
  ⟨i.1, i.2.1, f.unop ≫ i.2.2⟩

/-- Restriction: coefficients are restricted by `O.map f`, and basis arrows
are precomposed by `f.unop`. This is a linear map into restriction of scalars. -/
noncomputable def map {V W : Cᵒᵖ} (f : V ⟶ W) :
    obj O M V ⟶ (ModuleCat.restrictScalars ((coefficients O).map f).hom).obj
      (obj O M W) :=
  ModuleCat.ofHom (X := obj O M V)
    (Y := (ModuleCat.restrictScalars ((coefficients O).map f).hom).obj (obj O M W))
    (Finsupp.linearCombination _
    (fun i => (Finsupp.single (indexMap O M f i) 1 :
      (ModuleCat.restrictScalars ((coefficients O).map f).hom).obj (obj O M W))))

@[simp] theorem map_single {V W : Cᵒᵖ} (f : V ⟶ W) (i : Index O M V)
    (r : (coefficients O).obj V) :
    map O M f (Finsupp.single i r) =
      Finsupp.single (indexMap O M f i) ((coefficients O).map f r) := by
  change (Finsupp.linearCombination _ _ (Finsupp.single i r) :
    (ModuleCat.restrictScalars ((coefficients O).map f).hom).obj (obj O M W)) = _
  rw [Finsupp.linearCombination_single]
  change ((coefficients O).map f r) • Finsupp.single (indexMap O M f i) 1 = _
  simp [Finsupp.smul_single]

/-- Restriction along an identity. -/
theorem map_id_apply (V : Cᵒᵖ) (x : sections O M V) :
    map O M (𝟙 V) x = x := by
  induction x using Finsupp.induction with
  | zero => simp
  | @single_add i r x hi hr ih =>
    rw [(map O M (𝟙 V)).hom.map_add, map_single, ih]
    congr 1
    simp [indexMap, RingCat.id_apply]
    rfl

/-- Restriction along a composite. -/
theorem map_comp_apply {V W T : Cᵒᵖ} (f : V ⟶ W) (g : W ⟶ T)
    (x : sections O M V) :
    map O M (f ≫ g) x = map O M g (map O M f x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | @single_add i r x hi hr ih =>
    rw [(map O M (f ≫ g)).hom.map_add, (map O M f).hom.map_add,
      (map O M g).hom.map_add, ih]
    congr 1
    change map O M (f ≫ g) (Finsupp.single i r) =
      map O M g (map O M f (Finsupp.single i r))
    rw [map_single, map_single, map_single]
    simp [indexMap, Category.assoc, Functor.map_comp, RingCat.comp_apply,
      CommRingCat.comp_apply]
    rfl

/-- The explicitly constructed presheaf of free modules. -/
noncomputable def presheaf : PresheafOfModules.{max u v w z} (coefficients O) where
  obj := obj O M
  map := map O M
  map_id V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact map_id_apply O M V x
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact map_comp_apply O M f g x

/-- The augmentation sends the basis triple `(U,s,f)` to `M(f)(s)`. -/
noncomputable def augmentationApp (V : Cᵒᵖ) : obj O M V ⟶ M.obj V :=
  ModuleCat.ofHom (Finsupp.linearCombination _ (fun i => M.map i.2.2.op i.2.1))

@[simp] theorem augmentationApp_single (V : Cᵒᵖ) (i : Index O M V)
    (r : (coefficients O).obj V) :
    augmentationApp O M V (Finsupp.single i r) = r • M.map i.2.2.op i.2.1 := by
  change Finsupp.linearCombination _ _ (Finsupp.single i r) = _
  exact Finsupp.linearCombination_single _ _ _

@[simp] theorem augmentationApp_generator (V : Cᵒᵖ) (i : Index O M V) :
    augmentationApp O M V (Finsupp.single i 1) = M.map i.2.2.op i.2.1 := by simp

/-- The augmentation commutes with restriction. -/
theorem augmentation_naturality {V W : Cᵒᵖ} (f : V ⟶ W) (x : sections O M V) :
    augmentationApp O M W (map O M f x) = M.map f (augmentationApp O M V x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | @single_add i r x hi hr ih =>
    rw [(map O M f).hom.map_add, (augmentationApp O M W).hom.map_add,
      (augmentationApp O M V).hom.map_add, (M.map f).hom.map_add, ih]
    congr 1
    rw [map_single, augmentationApp_single, augmentationApp_single, M.map_smul]
    simp [indexMap, PresheafOfModules.map_comp_apply]

/-- The presheaf augmentation, with its explicit components. -/
noncomputable def augmentation : presheaf O M ⟶ M where
  app := augmentationApp O M
  naturality f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact augmentation_naturality O M f x

/-- Every section is the image of the generator labelled by itself and the identity.
In particular no assumption about global sections occurs. -/
theorem augmentationApp_surjective (V : Cᵒᵖ) :
    Function.Surjective (augmentationApp O M V) := by
  intro s
  refine ⟨Finsupp.single ⟨V.unop, s, 𝟙 V.unop⟩ 1, ?_⟩
  simp

end SheafOfModules.RingedSite.ExplicitFreePresheaf
