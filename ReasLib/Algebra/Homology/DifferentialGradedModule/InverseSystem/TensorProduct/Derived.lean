module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.HomOver
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Derived.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stagewise relative derived tensor towers

For a right object of `D(ℕ, A)` and a left object of the corresponding global derived
category, this file forms the inverse system whose stage `n` is their relative derived tensor
over `A n`.  The transition API is stated for every inequality, so downstream arguments do not
need to unfold the successor presentation of the tower.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.TensorProduct.Derived

variable {R : Type u} [CommRing R]
variable {A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)}
variable [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]

section

variable {B C : CochainDGAlgebra.{u, x} R}
variable [∀ i : ℤ, Small.{v} (B.X i)] [∀ i : ℤ, Small.{v} (C.X i)]

private theorem mapOver_right_naturality (φ : B ⟶ C)
    {M M₂ : DifferentialGradedModule.Derived.Category.{u, v} B}
    {M' M₂' : DifferentialGradedModule.Derived.Category.{u, v} C}
    {N : DifferentialGradedModule.Derived.Category.{u, w} B.opposite}
    {N' : DifferentialGradedModule.Derived.Category.{u, w} C.opposite}
    (a : M ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ).obj M')
    (a' : M₂ ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ).obj M₂')
    (b : M ⟶ M₂) (b' : M' ⟶ M₂')
    (g : N ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N')
    (h : a ≫ (CochainDGAlgebra.Hom.Derived.restriction φ).map b' = b ≫ a') :
    DifferentialGradedModule.TensorProduct.Derived.mapOver φ a g ≫
        ((DifferentialGradedModule.TensorProduct.Derived.functor C).map b').app N' =
      ((DifferentialGradedModule.TensorProduct.Derived.functor B).map b).app N ≫
        DifferentialGradedModule.TensorProduct.Derived.mapOver φ a' g := by
  have hr := NatTrans.congr_app
    ((DifferentialGradedModule.TensorProduct.Derived.restrictNatTrans φ).naturality b') N'
  change ((DifferentialGradedModule.TensorProduct.Derived.functor B).map
      ((CochainDGAlgebra.Hom.Derived.restriction φ).map b')).app
        ((CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N') ≫
      DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M₂' N' =
    DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M' N' ≫
      ((DifferentialGradedModule.TensorProduct.Derived.functor C).map b').app N' at hr
  unfold DifferentialGradedModule.TensorProduct.Derived.mapOver
  simp only [Category.assoc]
  rw [← hr, NatTrans.naturality_assoc]
  simpa only [Functor.map_comp, NatTrans.comp_app, Category.assoc] using
    congrArg (fun t ↦
      ((DifferentialGradedModule.TensorProduct.Derived.functor B).map t).app N ≫
        ((DifferentialGradedModule.TensorProduct.Derived.functor B).obj
          ((CochainDGAlgebra.Hom.Derived.restriction φ).obj M₂')).map g ≫
        DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M₂' N') h

private theorem mapOver_left_naturality (φ : B ⟶ C)
    {M : DifferentialGradedModule.Derived.Category.{u, v} B}
    {M' : DifferentialGradedModule.Derived.Category.{u, v} C}
    {N N₂ : DifferentialGradedModule.Derived.Category.{u, w} B.opposite}
    {N' N₂' : DifferentialGradedModule.Derived.Category.{u, w} C.opposite}
    (a : M ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ).obj M')
    (g : N ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N')
    (g' : N₂ ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N₂')
    (b : N ⟶ N₂) (b' : N' ⟶ N₂')
    (h : g ≫ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).map b' = b ≫ g') :
    DifferentialGradedModule.TensorProduct.Derived.mapOver φ a g ≫
        ((DifferentialGradedModule.TensorProduct.Derived.functor C).obj M').map b' =
      ((DifferentialGradedModule.TensorProduct.Derived.functor B).obj M).map b ≫
        DifferentialGradedModule.TensorProduct.Derived.mapOver φ a g' := by
  have hr := ((DifferentialGradedModule.TensorProduct.Derived.restrictNatTrans φ).app M').naturality b'
  change ((DifferentialGradedModule.TensorProduct.Derived.functor B).obj
      ((CochainDGAlgebra.Hom.Derived.restriction φ).obj M')).map
        ((CochainDGAlgebra.Hom.Derived.restriction φ.opposite).map b') ≫
      DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M' N₂' =
    DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M' N' ≫
      ((DifferentialGradedModule.TensorProduct.Derived.functor C).obj M').map b' at hr
  unfold DifferentialGradedModule.TensorProduct.Derived.mapOver
  simp only [Category.assoc]
  rw [← hr, ← Functor.map_comp_assoc, h, Functor.map_comp,
    Category.assoc, ← NatTrans.naturality_assoc]

private theorem cancel_conjugated_map
    {C₀ C₁ : Type*} [Category* C₀] [Category* C₁] (F : C₀ ⥤ C₁)
    {X Y : C₀} (e : X ≅ Y) {Z W : C₁} (d : Z ≅ W)
    (g : W ⟶ F.obj Y) (f : Z ⟶ F.obj X)
    (h : d.hom ≫ g ≫ F.map e.inv = f) :
    f ≫ F.map e.hom = d.hom ≫ g := by
  rw [← h]
  simp only [Category.assoc]
  rw [← F.map_comp, e.inv_hom_id, F.map_id, Category.comp_id]

end

section

open CochainDGAlgebra.Hom.Derived
open DifferentialGradedModule.TensorProduct.Derived

variable {B : CochainDGAlgebra.{u, x} R} [∀ n : ℤ, Small.{v} (B.X n)]

/-- Transport identity change of scalars along equal DGA maps, including opposite maps. -/
private theorem mapOver_refl_transport (φ : B ⟶ B) (h : φ = 𝟙 B)
    (hop : φ.opposite = CochainDGAlgebra.Hom.id B.opposite)
    (M : DifferentialGradedModule.Derived.Category.{u, v} B)
    (N : DifferentialGradedModule.Derived.Category.{u, w} B.opposite) :
    mapOver φ
      ((restrictionIdIso B ≪≫ eqToIso (congrArg restriction h.symm)).hom.app M)
      ((restrictionIdIso B.opposite ≪≫ eqToIso (congrArg restriction hop.symm)).hom.app N) =
      𝟙 (obj B M N) := by
  subst φ
  change mapOver (𝟙 B)
    ((restrictionIdIso B).hom.app M ≫ 𝟙 _)
    ((opRestrictionIdIso B).hom.app N) = _
  rw [Category.comp_id]
  exact mapOver_refl B M N

end

/-- The stagewise relative derived tensor of a right and a left global derived module system. -/
@[stacks 0GZI "stagewise relative derived tensor over an inverse DGA system"]
noncomputable abbrev stage
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (n : ℕ) : DerivedCategory (ModuleCat.{max v w} R) :=
  DifferentialGradedModule.TensorProduct.Derived.obj (A.obj (op n))
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).obj M)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A n).obj N)

/-- A cross-index morphism of left global derived systems induces a cross-index morphism of
their relative derived tensor stages. -/
@[stacks 0GZI "cross-index map of stagewise relative derived tensors"]
noncomputable def mapLeftLE
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    {i j : ℕ} {hij : i ≤ j}
    (g : DifferentialGradedModule.InverseSystem.Derived.Left.HomOver A N N' hij) :
    stage M N j ⟶ stage M N' i :=
  DifferentialGradedModule.TensorProduct.Derived.mapOver (A.transitionMap hij)
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A hij).app M)
    g

/-- The relative derived tensor transition from stage `j` to stage `i`, for `i ≤ j`. -/
@[stacks 0GZI "transition of the stagewise relative derived tensor tower"]
noncomputable def mapLE
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) : stage M N j ⟶ stage M N i :=
  mapLeftLE M
    (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A N hij)

/-- Tensoring the identity cross-index map gives the identity stage map. -/
@[simp]
theorem mapLeftLE_id
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (i : ℕ) :
    mapLeftLE M
        (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.id A N i) =
      𝟙 (stage M N i) := by
  have h := NatTrans.congr_app
    (DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison_refl A i) M
  exact (congrArg (fun t ↦ DifferentialGradedModule.TensorProduct.Derived.mapOver
      (A.transitionMap (le_refl i)) t
      (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.id A N i)) h).trans
    (mapOver_refl_transport (A.transitionMap (le_refl i)) (A.transitionMap_refl i)
      (SequentialInverseSystem.transitionMap_refl
        (A ⋙ CochainDGAlgebra.oppositeFunctor R) i)
      ((DifferentialGradedModule.InverseSystem.Derived.eval A i).obj M)
      ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A i).obj N))

/-- Tensoring consecutive cross-index left maps agrees with tensoring their composite. -/
theorem mapLeftLE_comp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {L N P : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    {i j k : ℕ} {hij : i ≤ j} {hjk : j ≤ k}
    (f : DifferentialGradedModule.InverseSystem.Derived.Left.HomOver A L N hjk)
    (g : DifferentialGradedModule.InverseSystem.Derived.Left.HomOver A N P hij) :
    mapLeftLE M f ≫ mapLeftLE M g =
      mapLeftLE M
        (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.comp f g) := sorry

/-- Tensoring a canonical left-system transition recovers the tensor-tower transition. -/
@[simp]
theorem mapLeftLE_transition
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) :
    mapLeftLE M
        (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A N hij) =
      mapLE M N hij := rfl

/-- The tensor transition over a reflexive inequality is the identity. -/
@[simp]
theorem mapLE_refl
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (i : ℕ) : mapLE M N (le_refl i) = 𝟙 (stage M N i) := by
  rw [mapLE, DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition_refl, mapLeftLE_id]

/-- Relative derived tensor transitions compose through every intermediate index. -/
theorem mapLE_comp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    mapLE M N (Nat.le_trans hij hjk) = mapLE M N hjk ≫ mapLE M N hij := by
  rw [mapLE, DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition_comp, ← mapLeftLE_comp]
  rfl

/-- The adjacent transition of the stagewise relative derived tensor tower. -/
noncomputable abbrev step
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (n : ℕ) : stage M N (n + 1) ⟶ stage M N n :=
  mapLE M N (Nat.le_add_right n 1)

/-- The inverse system of stagewise relative derived tensors of two global derived module
systems. -/
@[stacks 0GZI "stagewise relative derived tensor tower"]
noncomputable def tower
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{max v w} R)) :=
  Functor.ofOpSequence (X := fun n ↦ stage M N n) (step M N)

/-- Evaluation of the stagewise relative derived tensor tower. -/
@[simp]
theorem tower_obj
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (n : ℕ) : (tower M N).obj (op n) = stage M N n := rfl

/-- The successor map of the tensor tower is its adjacent tensor transition. -/
@[simp]
theorem tower_stepMap
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    (n : ℕ) : (tower M N).stepMap n = step M N n := by
  exact Functor.ofOpSequence_map_homOfLE_succ (step M N) n

/-- Every transition of the tensor tower is the canonical map induced over the corresponding
DGA transition. -/
@[stacks 0GZI "arbitrary transition in a relative derived tensor tower"]
theorem tower_transitionMap
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) :
    (tower M N).transitionMap hij = mapLE M N hij := by
  induction j, hij using Nat.le_induction with
  | base =>
      rw [SequentialInverseSystem.transitionMap_refl, mapLE_refl]
      rfl
  | succ j hij ih =>
      rw [SequentialInverseSystem.transitionMap_succ_factor (tower M N) hij, ih]
      rw [show (tower M N).stepMap j = step M N j from
        Functor.ofOpSequence_map_homOfLE_succ (step M N) j]
      exact (mapLE_comp M N hij (Nat.le_add_right j 1)).symm

namespace RepresentedLeft

/-- The source-shaped stagewise relative derived tensor attached to an ordinary left DG-module
system. -/
@[stacks 0GZI "stagewise relative derived tensor for an ordinary left module system"]
noncomputable abbrev stage
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (n : ℕ) : DerivedCategory (ModuleCat.{max v w} R) :=
  DifferentialGradedModule.TensorProduct.Derived.obj (A.obj (op n))
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).obj M)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.stageSource A n).obj N)

/-- Derived stage evaluation identifies the canonical global tensor stage with the stagewise
tensor of the original left DG-module system. -/
@[stacks 0GZI "comparison with the represented stagewise relative derived tensor"]
noncomputable def stageIso
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (n : ℕ) :
    DifferentialGradedModule.InverseSystem.TensorProduct.Derived.stage M
        ((DifferentialGradedModule.InverseSystem.Derived.Left.Q A).obj N) n ≅
      stage M N n :=
  ((DifferentialGradedModule.TensorProduct.Derived.functor (A.obj (op n))).obj
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).obj M)).mapIso
      ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A n).app N)

/-- A derived cross-index morphism of ordinary left systems induces a cross-index morphism of
their represented relative derived tensor stages. -/
@[stacks 0GZI "cross-index map of represented relative derived tensors"]
noncomputable def mapLeftLE
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A}
    {i j : ℕ} {hij : i ≤ j}
    (g : DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver
      A N N' hij) : stage M N j ⟶ stage M N' i :=
  DifferentialGradedModule.TensorProduct.Derived.mapOver (A.transitionMap hij)
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A hij).app M)
    g

/-- The tensor transition attached to an ordinary left DG-module system. -/
@[stacks 0GZI "transition of a represented relative derived tensor tower"]
noncomputable def mapLE
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) : stage M N j ⟶ stage M N i :=
  mapLeftLE M
    (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.transition
      A N hij)

/-- Tensoring the identity derived cross-index map gives the identity represented stage map. -/
@[simp]
theorem mapLeftLE_id
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (i : ℕ) :
    mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.id A N i) =
      𝟙 (stage M N i) := by
  have h := NatTrans.congr_app
    (DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison_refl A i) M
  exact (congrArg (fun t ↦ DifferentialGradedModule.TensorProduct.Derived.mapOver
      (A.transitionMap (le_refl i)) t
      (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.id A N i)) h).trans
    (mapOver_refl_transport (A.transitionMap (le_refl i)) (A.transitionMap_refl i)
      (SequentialInverseSystem.transitionMap_refl
        (A ⋙ CochainDGAlgebra.oppositeFunctor R) i)
      ((DifferentialGradedModule.InverseSystem.Derived.eval A i).obj M)
      ((DifferentialGradedModule.InverseSystem.Derived.Left.stageSource A i).obj N))

/-- Tensoring consecutive derived cross-index maps of ordinary left systems agrees with
tensoring their composite. -/
theorem mapLeftLE_comp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {L N P : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A}
    {i j k : ℕ} {hij : i ≤ j} {hjk : j ≤ k}
    (f : DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver A L N hjk)
    (g : DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver A N P hij) :
    mapLeftLE M f ≫ mapLeftLE M g =
      mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.comp f g) := sorry

/-- Tensoring the canonical derived transition of an ordinary left system recovers the
represented tensor-tower transition. -/
@[simp]
theorem mapLeftLE_transition
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) :
    mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.transition
          A N hij) = mapLE M N hij := rfl

/-- The represented tensor transition over a reflexive inequality is the identity. -/
@[simp]
theorem mapLE_refl
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (i : ℕ) : mapLE M N (le_refl i) = 𝟙 (stage M N i) := by
  rw [mapLE, DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.transition_refl, mapLeftLE_id]

/-- Represented relative derived tensor transitions compose through every intermediate
index. -/
theorem mapLE_comp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    mapLE M N (Nat.le_trans hij hjk) = mapLE M N hjk ≫ mapLE M N hij := by
  rw [mapLE, DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.transition_comp, ← mapLeftLE_comp]
  rfl

/-- The adjacent transition of the represented relative derived tensor tower. -/
noncomputable abbrev step
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (n : ℕ) : stage M N (n + 1) ⟶ stage M N n :=
  mapLE M N (Nat.le_add_right n 1)

/-- The canonical tensor tower associated to a global derived right system and an ordinary left
DG-module system. -/
@[stacks 0GZI "relative derived tensor tower of an ordinary left module system"]
noncomputable def tower
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A) :
    SequentialInverseSystem (DerivedCategory (ModuleCat.{max v w} R)) :=
  Functor.ofOpSequence (X := fun n ↦ stage M N n) (step M N)

/-- Evaluation of the represented relative derived tensor tower. -/
@[simp]
theorem tower_obj
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    (n : ℕ) : (tower M N).obj (op n) = stage M N n := rfl

/-- Every transition of the represented tensor tower is its canonical stagewise tensor map. -/
@[stacks 0GZI "arbitrary transition in a represented relative derived tensor tower"]
theorem tower_transitionMap
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    {i j : ℕ} (hij : i ≤ j) :
    (tower M N).transitionMap hij = mapLE M N hij := by
  induction j, hij using Nat.le_induction with
  | base =>
      rw [SequentialInverseSystem.transitionMap_refl, mapLE_refl]
      rfl
  | succ j hij ih =>
      rw [SequentialInverseSystem.transitionMap_succ_factor (tower M N) hij, ih]
      rw [show (tower M N).stepMap j = step M N j from
        Functor.ofOpSequence_map_homOfLE_succ (step M N) j]
      exact (mapLE_comp M N hij (Nat.le_add_right j 1)).symm

/-- The stage comparisons commute with every morphism of the indexing category. -/
theorem stageIso_naturality
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A)
    {i j : ℕᵒᵖ} (f : i ⟶ j) :
    (DifferentialGradedModule.InverseSystem.TensorProduct.Derived.tower M
          ((DifferentialGradedModule.InverseSystem.Derived.Left.Q A).obj N)).map f ≫
        (stageIso M N j.unop).hom =
      (stageIso M N i.unop).hom ≫ (tower M N).map f := by
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  have hji : j ≤ i := leOfHom f.unop
  have hf : f = (homOfLE hji).op := Subsingleton.elim _ _
  subst f
  change
    (DifferentialGradedModule.InverseSystem.TensorProduct.Derived.tower M
      ((DifferentialGradedModule.InverseSystem.Derived.Left.Q A).obj N)).transitionMap hji ≫
        (stageIso M N j).hom =
      (stageIso M N i).hom ≫ (tower M N).transitionMap hji
  rw [DifferentialGradedModule.InverseSystem.TensorProduct.Derived.tower_transitionMap,
    tower_transitionMap]
  apply mapOver_left_naturality
  exact cancel_conjugated_map
    (DifferentialGradedModule.InverseSystem.Derived.Left.restriction A hji)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A j).app N)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A i).app N)
    (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.transition A N hji)
    (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A
      ((DifferentialGradedModule.InverseSystem.Derived.Left.Q A).obj N) hji)
    (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal_transition
      A N hji)

/-- The global-derived and source-shaped constructions give canonically isomorphic relative
derived tensor towers. -/
@[stacks 0GZI "comparison of global and represented relative derived tensor towers"]
noncomputable def towerIso
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A) :
    DifferentialGradedModule.InverseSystem.TensorProduct.Derived.tower M
        ((DifferentialGradedModule.InverseSystem.Derived.Left.Q A).obj N) ≅
      tower M N :=
  NatIso.ofComponents (fun n ↦ stageIso M N n.unop) (stageIso_naturality M N)

/-- The forward component of the global-to-represented tower comparison is the stage
comparison. -/
@[simp]
theorem towerIso_hom_app
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A) (n : ℕ) :
    (towerIso M N).hom.app (op n) = (stageIso M N n).hom := rfl

/-- The inverse component of the global-to-represented tower comparison is the inverse stage
comparison. -/
@[simp]
theorem towerIso_inv_app
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.LeftSystem.{u, x, w} A) (n : ℕ) :
    (towerIso M N).inv.app (op n) = (stageIso M N n).inv := rfl

end RepresentedLeft

/-- The stagewise action of a morphism in the right global derived module category. -/
noncomputable def mapRightApp
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M') (n : ℕ) : stage M N n ⟶ stage M' N n :=
  ((DifferentialGradedModule.TensorProduct.Derived.functor (A.obj (op n))).map
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).map f)).app
      ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A n).obj N)

/-- Stagewise right-factor maps commute with adjacent tensor-tower transitions. -/
theorem mapRightApp_naturality
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M') (n : ℕ) :
    (tower M N).stepMap n ≫ mapRightApp N f n =
      mapRightApp N f (n + 1) ≫ (tower M' N).stepMap n := by
  rw [tower_stepMap, tower_stepMap]
  exact mapOver_right_naturality (A.transitionMap (Nat.le_add_right n 1))
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A
      (Nat.le_add_right n 1)).app M)
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A
      (Nat.le_add_right n 1)).app M')
    ((DifferentialGradedModule.InverseSystem.Derived.eval A (n + 1)).map f)
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).map f)
    (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A N
      (Nat.le_add_right n 1))
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A
      (Nat.le_add_right n 1)).naturality f).symm

/-- A morphism of right global derived systems acts on their tensor towers. -/
noncomputable def mapRight
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M') : tower M N ⟶ tower M' N :=
  NatTrans.ofOpSequence (mapRightApp N f) (mapRightApp_naturality N f)

/-- The component of the tower map induced by a right-system morphism is its stagewise derived
tensor map. -/
@[simp]
theorem mapRight_app
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M') (n : ℕ) :
    (mapRight N f).app (op n) = mapRightApp N f n := rfl

/-- Stagewise right-factor maps commute with every tensor-tower transition. -/
theorem mapRightApp_naturalityLE
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M') {i j : ℕ} (hij : i ≤ j) :
    (tower M N).transitionMap hij ≫ mapRightApp N f i =
      mapRightApp N f j ≫ (tower M' N).transitionMap hij := by
  exact (mapRight N f).naturality (homOfLE hij).op

/-- The identity right-system morphism induces the identity tensor-tower map. -/
@[simp]
theorem mapRight_id
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A) :
    mapRight N (𝟙 M) = 𝟙 (tower M N) := by
  apply NatTrans.ext
  funext n
  cases n
  simp [mapRight, mapRightApp]

/-- Tensor-tower maps in the right factor preserve composition. -/
@[simp]
theorem mapRight_comp
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A)
    {L M P : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : L ⟶ M) (g : M ⟶ P) :
    mapRight N (f ≫ g) = mapRight N f ≫ mapRight N g := by
  apply NatTrans.ext
  funext n
  cases n
  simp [mapRight, mapRightApp]

/-- The stagewise action of a morphism in the left global derived module category. -/
noncomputable def mapLeftApp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') (n : ℕ) : stage M N n ⟶ stage M N' n :=
  ((DifferentialGradedModule.TensorProduct.Derived.functor (A.obj (op n))).obj
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n).obj M)).map
      ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A n).map g)

/-- Stagewise left-factor maps commute with adjacent tensor-tower transitions. -/
theorem mapLeftApp_naturality
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') (n : ℕ) :
    (tower M N).stepMap n ≫ mapLeftApp M g n =
      mapLeftApp M g (n + 1) ≫ (tower M N').stepMap n := by
  rw [tower_stepMap, tower_stepMap]
  exact mapOver_left_naturality (A.transitionMap (Nat.le_add_right n 1))
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A
      (Nat.le_add_right n 1)).app M)
    (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A N
      (Nat.le_add_right n 1))
    (DifferentialGradedModule.InverseSystem.Derived.Left.HomOver.transition A N'
      (Nat.le_add_right n 1))
    ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A (n + 1)).map g)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A n).map g)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.comparison A
      (Nat.le_add_right n 1)).naturality g).symm

/-- A morphism of left global derived systems acts on their tensor towers. -/
noncomputable def mapLeft
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') : tower M N ⟶ tower M N' :=
  NatTrans.ofOpSequence (mapLeftApp M g) (mapLeftApp_naturality M g)

/-- The component of the tower map induced by a left-system morphism is its stagewise derived
tensor map. -/
@[simp]
theorem mapLeft_app
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') (n : ℕ) :
    (mapLeft M g).app (op n) = mapLeftApp M g n := rfl

/-- Stagewise left-factor maps commute with every tensor-tower transition. -/
theorem mapLeftApp_naturalityLE
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') {i j : ℕ} (hij : i ≤ j) :
    (tower M N).transitionMap hij ≫ mapLeftApp M g i =
      mapLeftApp M g j ≫ (tower M N').transitionMap hij := by
  exact (mapLeft M g).naturality (homOfLE hij).op

/-- The identity left-system morphism induces the identity tensor-tower map. -/
@[simp]
theorem mapLeft_id
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A) :
    mapLeft M (𝟙 N) = 𝟙 (tower M N) := by
  apply NatTrans.ext
  funext n
  cases n
  simp [mapLeft, mapLeftApp]

/-- Tensor-tower maps in the left factor preserve composition. -/
@[simp]
theorem mapLeft_comp
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {L N P : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (f : L ⟶ N) (g : N ⟶ P) :
    mapLeft M (f ≫ g) = mapLeft M f ≫ mapLeft M g := by
  apply NatTrans.ext
  funext n
  cases n
  simp [mapLeft, mapLeftApp]

/-- The right and left actions on stagewise relative derived tensor towers commute. -/
theorem mapRight_mapLeft
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (f : M ⟶ M') (g : N ⟶ N') :
    mapRight N f ≫ mapLeft M' g = mapLeft M g ≫ mapRight N' f := by
  ext n
  exact (((DifferentialGradedModule.TensorProduct.Derived.functor (A.obj n)).map
    ((DifferentialGradedModule.InverseSystem.Derived.eval A n.unop).map f)).naturality
      ((DifferentialGradedModule.InverseSystem.Derived.Left.eval A n.unop).map g)).symm

/-- Stagewise relative derived tensor towers are functorial in both global derived module
systems. -/
@[stacks 0GZI "bifunctor of stagewise relative derived tensor towers"]
noncomputable def functor
    (A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R))
    [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)] :
    DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A ⥤
      DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A ⥤
        SequentialInverseSystem (DerivedCategory (ModuleCat.{max v w} R)) where
  obj M :=
    { obj := tower M
      map := mapLeft M
      map_id N := mapLeft_id M N
      map_comp f g := mapLeft_comp M f g }
  map f :=
    { app := fun N ↦ mapRight N f
      naturality N N' g := (mapRight_mapLeft f g).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact mapRight_id M N
  map_comp f g := by
    apply NatTrans.ext
    funext N
    exact mapRight_comp N f g

/-- Evaluating the tensor-tower bifunctor gives the canonical stagewise tensor tower. -/
@[simp]
theorem functor_obj_obj
    (A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R))
    [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A) :
    ((functor A).obj M).obj N = tower M N := rfl

/-- The outer action of the tensor-tower bifunctor is the canonical right-factor tower map. -/
@[simp]
theorem functor_map_app
    (A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R))
    [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
    {M M' : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A}
    (f : M ⟶ M')
    (N : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A) :
    ((functor A).map f).app N = mapRight N f := rfl

/-- The inner action of the tensor-tower bifunctor is the canonical left-factor tower map. -/
@[simp]
theorem functor_obj_map
    (A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R))
    [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {N N' : DifferentialGradedModule.InverseSystem.Derived.Left.Category.{u, x, w} A}
    (g : N ⟶ N') :
    ((functor A).obj M).map g = mapLeft M g := rfl

end DifferentialGradedModule.InverseSystem.TensorProduct.Derived
