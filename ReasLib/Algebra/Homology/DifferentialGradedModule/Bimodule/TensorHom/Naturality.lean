module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Naturality
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized

/-!
# Naturality of the Differential Graded Tensor-Hom Equivalence

The degreewise tensor-Hom equivalence and its Hom-complex isomorphism are contravariantly natural
in the tensor source and bimodule variables and covariantly natural in the target.  The statements
use the shared enriched Hom-complex precomposition and postcomposition maps, so downstream
constructions can rewrite whole cochain maps without unfolding currying representatives.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open DifferentialGradedModule
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.TensorHom


variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}
variable {N N' : DifferentialGradedBimodule.{u, v, w, x} A B}
variable {M M' : DifferentialGradedModule.{u, v} A}
variable {P P' : DifferentialGradedModule.{u, v} B}

private theorem naturality_map_square {C : Type*} {D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y Y' Z : C} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Y'} {d : Y' ⟶ Z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, ← F.map_comp, h]

set_option backward.isDefEq.respectTransparency false in
private theorem naturality_mate_eq {C : Type*} {D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (h : ∀ (X : C) (Y : D) (g : X ⟶ R₁.obj Y),
      (adj₂.homEquiv X Y).symm (g ≫ β.app Y) =
        α.app X ≫ (adj₁.homEquiv X Y).symm g) :
    β = conjugateEquiv adj₁ adj₂ α := by
  ext Y
  apply (adj₂.homEquiv (R₁.obj Y) Y).symm.injective
  erw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  have hh := h (R₁.obj Y) Y (𝟙 _)
  simp only [Category.id_comp, Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_id] at hh
  exact hh

private theorem naturality_inverse_square {C : Type*} [Category C]
    {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    (a : X ⟶ Y) (b : X' ⟶ Y') (h : a ≫ eY.hom = eX.hom ≫ b) :
    b ≫ eY.inv = eX.inv ≫ a := by
  apply (cancel_epi eX.hom).1
  calc
    eX.hom ≫ b ≫ eY.inv = (a ≫ eY.hom) ≫ eY.inv := by erw [h, Category.assoc]
    _ = a := by simp
    _ = eX.hom ≫ eX.inv ≫ a := by simp

private theorem naturality_comp_apply {C : CochainDGAlgebra.{u, w} R}
    {L₀ L₁ L₂ : DifferentialGradedModule.{u, v} C} {i j : ℤ}
    (g : GradedHom C L₁ L₂ j) (f : GradedHom C L₀ L₁ i) (n : ℤ) (z : L₀.X n) :
    gradedHomComp g f n z =
      cast (congrArg (fun t : ℤ ↦ (L₂.X t : Type v))
        (gradedHom_comp_index n i j)) (g (n + i) (f n z)) := by
  exact ModuleCat.castLinearMap_apply
    (congrArg L₂.X (gradedHom_comp_index n i j)) ((g (n + i)).comp (f n)) z

private theorem naturality_apply_cast {C : CochainDGAlgebra.{u, w} R}
    {L₀ L₁ : DifferentialGradedModule.{u, v} C} {k n n' : ℤ}
    (f : GradedHom C L₀ L₁ k) (h : n = n') (z : L₀.X n) :
    f n' (cast (congrArg (fun t : ℤ ↦ (L₀.X t : Type v)) h) z) =
      cast (congrArg (fun t : ℤ ↦ (L₁.X (t + k) : Type v)) h) (f n z) := by
  cases h
  rfl

private theorem naturality_castHom_apply {C : CochainDGAlgebra.{u, w} R}
    {L₀ L₁ : DifferentialGradedModule.{u, v} C} {k k' : ℤ}
    (h : k = k') (f : GradedHom C L₀ L₁ k) (n : ℤ) (z : L₀.X n) :
    castHom h f n z =
      cast (congrArg (fun t : ℤ ↦ (L₁.X (n + t) : Type v)) h) (f n z) := by
  cases h
  rfl

private theorem naturality_internalHom_cast {k k' : ℤ} (h : k = k')
    (g : (internalHom N P).X k) (q : ℤ) (x : N.X q) :
    asGradedHom N P
        (cast (congrArg (fun t : ℤ ↦ ((internalHom N P).X t : Type v)) h) g) q x =
      cast (congrArg (fun t : ℤ ↦ (P.X (q + t) : Type v)) h)
        (asGradedHom N P g q x) := by
  cases h
  rfl

private theorem naturality_precomp_apply {C : CochainDGAlgebra.{u, w} R}
    {L₀ L₁ L₂ : DifferentialGradedModule.{u, v} C}
    (f : L₀ ⟶ L₁) (k : ℤ) (g : GradedHom C L₁ L₂ k) (n : ℤ) (z : L₀.X n) :
    HomComplex.precompLinear (homToCompHom f) k g n z = g n (f.hom n z) := by
  erw [HomComplex.precompLinear_apply, naturality_castHom_apply, naturality_comp_apply]
  have hf : (homToCompHom f).val n z =
      cast (congrArg (fun t : ℤ ↦ (L₁.X t : Type v)) (add_zero n).symm)
        (f.hom n z) :=
    ModuleCat.castLinearMap_apply (congrArg L₁.X (add_zero n).symm) (f.hom n) z
  erw [hf, naturality_apply_cast g (add_zero n).symm]
  simp only [cast_cast, cast_eq]

private theorem naturality_postcomp_apply {C : CochainDGAlgebra.{u, w} R}
    {L₀ L₁ L₂ : DifferentialGradedModule.{u, v} C}
    (f : L₁ ⟶ L₂) (k : ℤ) (g : GradedHom C L₀ L₁ k) (n : ℤ) (z : L₀.X n) :
    HomComplex.postcompLinear (homToCompHom f) k g n z =
      f.hom (n + k) (g n z) := by
  erw [HomComplex.postcompLinear_apply, naturality_castHom_apply, naturality_comp_apply]
  have hf : (homToCompHom f).val (n + k) (g n z) =
      cast (congrArg (fun t : ℤ ↦ (L₂.X t : Type v)) (add_zero (n + k)).symm)
        (f.hom (n + k) (g n z)) :=
    ModuleCat.castLinearMap_apply (congrArg L₂.X (add_zero (n + k)).symm)
      (f.hom (n + k)) (g n z)
  erw [hf]
  simp only [cast_cast, cast_eq]

private theorem naturality_homEquiv_cast {k k' : ℤ} (h : k = k')
    (g : GradedHom B (Tensor.obj M N) P k) :
    homEquiv N M P k' (castHom h g) = castHom h (homEquiv N M P k g) := by
  cases h
  rfl

/-- Tensor-Hom currying is enriched-natural in an arbitrary homogeneous map of first
arguments. -/
@[stacks 09LN "enriched left naturality of DG tensor-Hom currying"]
theorem homEquiv_natural_left {i k : ℤ} (f : GradedHom A M' M i)
    (g : GradedHom B (Tensor.obj M N) P k) :
    homEquiv N M' P (i + k) (gradedHomComp g (Tensor.map N f)) =
      gradedHomComp (homEquiv N M P k g) f := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext q
  apply LinearMap.ext
  intro x
  change asGradedHom N P (homEquiv N M' P (i + k)
      (gradedHomComp g (Tensor.map N f)) p m) q x = _
  erw [homEquiv_apply_tmul, naturality_comp_apply, Tensor.map_tmul,
    naturality_apply_cast g (Tensor.mapDegree p q (p + q) i rfl),
    naturality_comp_apply, naturality_internalHom_cast (gradedHom_comp_index p i k),
    homEquiv_apply_tmul]
  simp only [cast_cast]

set_option maxHeartbeats 800000 in
/-- Tensor-Hom currying is degreewise natural in the DG bimodule argument. -/
@[stacks 09LN "enriched middle naturality of DG tensor-Hom currying"]
theorem homEquiv_natural_middle (f : N ⟶ N') (k : ℤ)
    (g : GradedHom B (Tensor.obj M N') P k) :
    homEquiv N M P k
        (HomComplex.precompLinear (homToCompHom (Tensor.mapBimodule M f)) k g) =
      HomComplex.postcompLinear (homToCompHom (InternalHom.precomp f P)) k
        (homEquiv N' M P k g) := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext q
  apply LinearMap.ext
  intro x
  change asGradedHom N P (homEquiv N M P k
      (HomComplex.precompLinear (homToCompHom (Tensor.mapBimodule M f)) k g) p m) q x = _
  erw [homEquiv_apply_tmul, naturality_precomp_apply, Tensor.mapBimodule_tmul]
  change _ = asGradedHom N P
    (HomComplex.postcompLinear (homToCompHom (InternalHom.precomp f P)) k
      (homEquiv N' M P k g) p m) q x
  erw [naturality_postcomp_apply, InternalHom.precomp_apply, homEquiv_apply_tmul]

/-- Tensor-Hom currying is enriched-natural in an arbitrary homogeneous target map. -/
@[stacks 09LN "enriched target naturality of DG tensor-Hom currying"]
theorem homEquiv_natural_target {j k : ℤ} (f : GradedHom B P P' j)
    (g : GradedHom B (Tensor.obj M N) P k) :
    homEquiv N M P' (k + j) (gradedHomComp f g) =
      gradedHomComp (internalHomMap N f) (homEquiv N M P k g) := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext q
  apply LinearMap.ext
  intro x
  change asGradedHom N P' (homEquiv N M P' (k + j) (gradedHomComp f g) p m) q x = _
  erw [homEquiv_apply_tmul, naturality_comp_apply, naturality_comp_apply,
    naturality_internalHom_cast (gradedHom_comp_index p k j)]
  change _ = cast
    (congrArg (fun t : ℤ ↦ (P'.X (q + t) : Type v)) (gradedHom_comp_index p k j))
    (gradedHomComp f (homEquiv N M P k g p m) q x)
  erw [naturality_comp_apply, homEquiv_apply_tmul,
    naturality_apply_cast f (curryDegree p q k)]
  simp only [cast_cast]

/-- Tensor-Hom uncurrying is enriched-natural in an arbitrary homogeneous map of first
arguments. -/
@[stacks 09LN "enriched left naturality of DG tensor-Hom uncurrying"]
theorem homEquiv_symm_natural_left {i k : ℤ} (f : GradedHom A M' M i)
    (g : GradedHom A M (internalHom N P) k) :
    (homEquiv N M' P (i + k)).symm (gradedHomComp g f) =
      gradedHomComp ((homEquiv N M P k).symm g) (Tensor.map N f) := by
  apply (homEquiv N M' P (i + k)).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (homEquiv_natural_left (N := N) f ((homEquiv N M P k).symm g)).symm

/-- Tensor-Hom uncurrying is degreewise natural in the DG bimodule argument. -/
@[stacks 09LN "enriched middle naturality of DG tensor-Hom uncurrying"]
theorem homEquiv_symm_natural_middle (f : N ⟶ N') (k : ℤ)
    (g : GradedHom A M (internalHom N' P) k) :
    (homEquiv N M P k).symm
        (HomComplex.postcompLinear (homToCompHom (InternalHom.precomp f P)) k g) =
      HomComplex.precompLinear (homToCompHom (Tensor.mapBimodule M f)) k
        ((homEquiv N' M P k).symm g) := by
  apply (homEquiv N M P (k)).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (homEquiv_natural_middle (N := N) f k ((homEquiv N' M P k).symm g)).symm

/-- Tensor-Hom uncurrying is enriched-natural in an arbitrary homogeneous target map. -/
@[stacks 09LN "enriched target naturality of DG tensor-Hom uncurrying"]
theorem homEquiv_symm_natural_target {j k : ℤ} (f : GradedHom B P P' j)
    (g : GradedHom A M (internalHom N P) k) :
    (homEquiv N M P' (k + j)).symm
        (gradedHomComp (internalHomMap N f) g) =
      gradedHomComp f ((homEquiv N M P k).symm g) := by
  apply (homEquiv N M P' (k + j)).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (homEquiv_natural_target (N := N) f ((homEquiv N M P k).symm g)).symm

/-- The Hom-complex tensor-Hom isomorphism is contravariantly natural in the first DG module. -/
@[stacks 09LN "DG tensor-Hom naturality in the first module"]
theorem homComplexIso_natural_left (f : CompHom M' M) :
    HomComplex.precomp ((Tensor.dgFunctor N).mapCompHom f) ≫
        (homComplexIso N M' P).hom =
      (homComplexIso N M P).hom ≫
        HomComplex.precomp f := by
  ext k g
  change homEquiv N M' P k
      (HomComplex.precompLinear ((Tensor.dgFunctor N).mapCompHom f) k g) =
    HomComplex.precompLinear f k (homEquiv N M P k g)
  simp only [HomComplex.precompLinear_apply]
  erw [naturality_homEquiv_cast, homEquiv_natural_left]
  rfl

/-- The Hom-complex tensor-Hom isomorphism is contravariantly natural in the DG bimodule. -/
@[stacks 09LN "DG tensor-Hom naturality in the bimodule"]
theorem homComplexIso_natural_middle (f : N ⟶ N') :
    HomComplex.precomp (homToCompHom (Tensor.mapBimodule M f)) ≫
        (homComplexIso N M P).hom =
      (homComplexIso N' M P).hom ≫
        HomComplex.postcomp (homToCompHom (InternalHom.precomp f P)) := by
  ext k g
  exact homEquiv_natural_middle f k g

/-- The Hom-complex tensor-Hom isomorphism is covariantly natural in the target DG module. -/
@[stacks 09LN "DG tensor-Hom naturality in the target module"]
theorem homComplexIso_natural_target (f : CompHom P P') :
    HomComplex.postcomp f ≫
        (homComplexIso N M P').hom =
      (homComplexIso N M P).hom ≫
        HomComplex.postcomp ((internalHomDgFunctor N).mapCompHom f) := by
  ext k g
  change homEquiv N M P' k (HomComplex.postcompLinear f k g) =
    HomComplex.postcompLinear ((internalHomDgFunctor N).mapCompHom f) k
      (homEquiv N M P k g)
  simp only [HomComplex.postcompLinear_apply]
  erw [naturality_homEquiv_cast, homEquiv_natural_target]
  rfl

/-- The inverse Hom-complex tensor-Hom isomorphism is contravariantly natural in the first DG
module. -/
@[stacks 09LN "inverse DG tensor-Hom naturality in the first module"]
theorem homComplexIso_inv_natural_left (f : CompHom M' M) :
    HomComplex.precomp f ≫ (homComplexIso N M' P).inv =
      (homComplexIso N M P).inv ≫
        HomComplex.precomp ((Tensor.dgFunctor N).mapCompHom f) := by
  exact naturality_inverse_square (homComplexIso N M P) (homComplexIso N M' P) _ _
    (homComplexIso_natural_left (N := N) (M := M) (P := P) f)

/-- The inverse Hom-complex tensor-Hom isomorphism is contravariantly natural in the DG
bimodule. -/
@[stacks 09LN "inverse DG tensor-Hom naturality in the bimodule"]
theorem homComplexIso_inv_natural_middle (f : N ⟶ N') :
    HomComplex.postcomp (homToCompHom (InternalHom.precomp f P)) ≫
        (homComplexIso N M P).inv =
      (homComplexIso N' M P).inv ≫
        HomComplex.precomp (homToCompHom (Tensor.mapBimodule M f)) := by
  exact naturality_inverse_square (homComplexIso N' M P) (homComplexIso N M P) _ _
    (homComplexIso_natural_middle (N := N) (M := M) (P := P) f)

/-- The inverse Hom-complex tensor-Hom isomorphism is covariantly natural in the target DG
module. -/
@[stacks 09LN "inverse DG tensor-Hom naturality in the target module"]
theorem homComplexIso_inv_natural_target (f : CompHom P P') :
    HomComplex.postcomp ((internalHomDgFunctor N).mapCompHom f) ≫
        (homComplexIso N M P').inv =
      (homComplexIso N M P).inv ≫ HomComplex.postcomp f := by
  exact naturality_inverse_square (homComplexIso N M P) (homComplexIso N M P') _ _
    (homComplexIso_natural_target (N := N) (M := M) (P := P) f)

namespace HomComplex

/-- The Hom-complex bifunctor after tensoring its contravariant argument with a fixed DG
bimodule. -/
@[stacks 09LN "source Hom-complex bifunctor for DG tensor-Hom"]
def source (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
        Comp R (DifferentialGradedModule.{u, v} B) ⥤
      CochainComplex (ModuleCat.{v} R) ℤ :=
  ((Tensor.dgFunctor N).mapComp.op.prod (𝟭 _)) ⋙
    DifferentialGradedCategory.HomComplex.bifunctor

/-- The Hom-complex bifunctor after applying fixed-source internal Hom to its covariant
argument. -/
@[stacks 09LN "target Hom-complex bifunctor for DG tensor-Hom"]
def target (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
        Comp R (DifferentialGradedModule.{u, v} B) ⥤
      CochainComplex (ModuleCat.{v} R) ℤ :=
  ((𝟭 _).prod (internalHomDgFunctor N).mapComp) ⋙
    DifferentialGradedCategory.HomComplex.bifunctor

/-- The componentwise Hom-complex tensor-Hom isomorphisms are natural in both module
arguments. -/
@[stacks 09LN "naturality of the DG tensor-Hom bifunctor isomorphism"]
theorem iso_naturality (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    {X Y : (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
      Comp R (DifferentialGradedModule.{u, v} B)} (f : X ⟶ Y) :
    (source N).map f ≫ (homComplexIso N Y.1.unop.obj Y.2.obj).hom =
      (homComplexIso N X.1.unop.obj X.2.obj).hom ≫ (target N).map f := by
  change (DifferentialGradedCategory.HomComplex.precomp
      ((Tensor.dgFunctor N).mapCompHom f.1.unop) ≫
      DifferentialGradedCategory.HomComplex.postcomp f.2) ≫ _ =
    _ ≫ (DifferentialGradedCategory.HomComplex.precomp f.1.unop ≫
      DifferentialGradedCategory.HomComplex.postcomp
        ((internalHomDgFunctor N).mapCompHom f.2))
  erw [Category.assoc,
    homComplexIso_natural_target (N := N) (M := Y.1.unop.obj) f.2, ← Category.assoc,
    homComplexIso_natural_left (N := N) (P := X.2.obj) f.1.unop, Category.assoc]

/-- The inverse componentwise Hom-complex tensor-Hom isomorphisms are natural in both module
arguments. -/
@[stacks 09LN "inverse naturality of the DG tensor-Hom bifunctor isomorphism"]
theorem iso_inv_naturality (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    {X Y : (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
      Comp R (DifferentialGradedModule.{u, v} B)} (f : X ⟶ Y) :
    (target N).map f ≫ (homComplexIso N Y.1.unop.obj Y.2.obj).inv =
      (homComplexIso N X.1.unop.obj X.2.obj).inv ≫ (source N).map f := by
  exact naturality_inverse_square
    (homComplexIso N X.1.unop.obj X.2.obj) (homComplexIso N Y.1.unop.obj Y.2.obj)
    _ _ (iso_naturality N f)

/-- The DG tensor-Hom isomorphism as a natural isomorphism of enriched Hom-complex
bifunctors. -/
@[stacks 09LN "natural isomorphism of DG tensor-Hom bifunctors"]
noncomputable def iso (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    source N ≅ target N :=
  NatIso.ofComponents
    (fun X ↦ homComplexIso N X.1.unop.obj X.2.obj)
    (fun f ↦ iso_naturality N f)

/-- The forward component of the enriched tensor-Hom natural isomorphism is currying. -/
@[simp, stacks 09LN "forward component of the DG tensor-Hom bifunctor isomorphism"]
theorem iso_hom_app (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (X : (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
      Comp R (DifferentialGradedModule.{u, v} B)) :
    (iso N).hom.app X = homComplexForward N X.1.unop.obj X.2.obj := by
  rfl

/-- The inverse component of the enriched tensor-Hom natural isomorphism is uncurrying. -/
@[simp, stacks 09LN "inverse component of the DG tensor-Hom bifunctor isomorphism"]
theorem iso_inv_app (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (X : (Comp R (DifferentialGradedModule.{u, v} A))ᵒᵖ ×
      Comp R (DifferentialGradedModule.{u, v} B)) :
    (iso N).inv.app X = homComplexBackward N X.1.unop.obj X.2.obj := by
  rfl

end HomComplex

/-- Closed linear tensor-Hom currying is natural in the first DG module. -/
@[stacks 09LN "left naturality of closed linear tensor-Hom currying"]
theorem compHomLinearEquiv_natural_left
    {X X' : Comp R (DifferentialGradedModule.{u, v} A)}
    {Y : Comp R (DifferentialGradedModule.{u, v} B)}
    (f : X' ⟶ X) (g : (Tensor.dgFunctor N).mapComp.obj X ⟶ Y) :
    compHomLinearEquiv N X' Y ((Tensor.dgFunctor N).mapComp.map f ≫ g) =
      f ≫ compHomLinearEquiv N X Y g := by
  apply Subtype.ext
  exact homEquiv_natural_left f.val g.val

/-- Closed linear tensor-Hom currying is natural in the DG bimodule. -/
@[stacks 09LN "middle naturality of closed linear tensor-Hom currying"]
theorem compHomLinearEquiv_natural_middle (f : N ⟶ N')
    (X : Comp R (DifferentialGradedModule.{u, v} A))
    (Y : Comp R (DifferentialGradedModule.{u, v} B))
    (g : (Tensor.dgFunctor N').mapComp.obj X ⟶ Y) :
    compHomLinearEquiv N X Y ((Tensor.sourceComp f).app X ≫ g) =
      compHomLinearEquiv N' X Y g ≫ (InternalHom.precompComp f).app Y := by
  apply Subtype.ext
  exact homEquiv_natural_middle f 0 g.val

/-- Closed linear tensor-Hom uncurrying is natural in the DG bimodule. -/
@[stacks 09LN "middle naturality of closed linear tensor-Hom uncurrying"]
theorem compHomLinearEquiv_symm_natural_middle (f : N ⟶ N')
    (X : Comp R (DifferentialGradedModule.{u, v} A))
    (Y : Comp R (DifferentialGradedModule.{u, v} B))
    (g : X ⟶ (internalHomDgFunctor N').mapComp.obj Y) :
    (compHomLinearEquiv N X Y).symm (g ≫ (InternalHom.precompComp f).app Y) =
      (Tensor.sourceComp f).app X ≫ (compHomLinearEquiv N' X Y).symm g := by
  apply (compHomLinearEquiv N X Y).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (compHomLinearEquiv_natural_middle f X Y ((compHomLinearEquiv N' X Y).symm g)).symm

namespace Closed

/-- Closed precomposition on internal Hom is the mate of the corresponding closed tensor
transformation in the DG bimodule parameter. -/
@[stacks 09LN "mate compatibility of closed DG tensor and internal Hom"]
theorem precomp_eq_conjugateEquiv (f : N ⟶ N') :
    InternalHom.precompComp f =
      conjugateEquiv (adjunction N') (adjunction N) (Tensor.sourceComp f) := by
  refine naturality_mate_eq (adjunction N') (adjunction N) (Tensor.sourceComp f)
    (InternalHom.precompComp f) ?_
  intro X Y g
  erw [adjunction_homEquiv N X Y, adjunction_homEquiv N' X Y]
  exact compHomLinearEquiv_symm_natural_middle f X Y g

/-- Closed tensor-Hom currying is natural in the differential graded bimodule parameter, expressed
through the bundled parameter functors. -/
@[stacks 09LN "parameter naturality of the closed DG tensor-Hom equivalence"]
theorem homEquiv_naturality_parameter {N N' : DifferentialGradedBimodule.{u, v, w, x} A B}
    (f : N ⟶ N')
    {M : Comp R (DifferentialGradedModule.{u, v} A)}
    {P : Comp R (DifferentialGradedModule.{u, v} B)}
    (g : ((Tensor.Closed.bimoduleFunctor (A := A) (B := B)).obj N').obj M ⟶ P) :
    (adjunction N).homEquiv M P
        (((Tensor.Closed.bimoduleFunctor (A := A) (B := B)).map f).app M ≫ g) =
      (adjunction N').homEquiv M P g ≫
        ((InternalHom.Closed.bimoduleFunctor (A := A) (B := B)).map f.op).app P := by
  erw [adjunction_homEquiv, adjunction_homEquiv]
  exact compHomLinearEquiv_natural_middle f M P g

/-- Closed relative tensor and internal Hom form an adjunction parametrized by the differential
graded bimodule. -/
@[stacks 09LN "parametrized closed DG tensor-Hom adjunction"]
def parametrizedAdjunction :
    Tensor.Closed.bimoduleFunctor.{u, v, v, w, x} (A := A) (B := B) ⊣₂
      InternalHom.Closed.bimoduleFunctor.{u, v, w, x} (A := A) (B := B) :=
  ParametrizedAdjunction.mk'
    (fun N ↦ adjunction N)
    (fun {N N'} f {M} {P} g ↦
      homEquiv_naturality_parameter (N := N) (N' := N') f (M := M) (P := P) g)

/-- The closed parametrized adjunction specializes to the fixed-bimodule tensor-Hom adjunction. -/
@[simp, stacks 09LN "closed parametrized DG tensor-Hom adjunction at a bimodule"]
theorem parametrizedAdjunction_adj (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    (parametrizedAdjunction (A := A) (B := B)).adj N = adjunction N := by
  rfl

end Closed

/-- Closed linear tensor-Hom currying is natural in the target DG module. -/
@[stacks 09LN "target naturality of closed linear tensor-Hom currying"]
theorem compHomLinearEquiv_natural_target
    (X : Comp R (DifferentialGradedModule.{u, v} A))
    {Y Y' : Comp R (DifferentialGradedModule.{u, v} B)}
    (f : Y ⟶ Y') (g : (Tensor.dgFunctor N).mapComp.obj X ⟶ Y) :
    compHomLinearEquiv N X Y' (g ≫ f) =
      compHomLinearEquiv N X Y g ≫
        (internalHomDgFunctor N).mapComp.map f := by
  apply Subtype.ext
  exact homEquiv_natural_target f.val g.val

set_option maxHeartbeats 800000 in
/-- Homotopy-category linear tensor-Hom currying is natural in the first DG module. -/
@[stacks 09LT "left naturality of homotopy linear tensor-Hom currying"]
theorem homotopyHomLinearEquiv_natural_left
    {X X' : K R (DifferentialGradedModule.{u, v} A)}
    {Y : K R (DifferentialGradedModule.{u, v} B)}
    (f : X' ⟶ X) (g : (Tensor.dgFunctor N).mapK.obj X ⟶ Y) :
    homotopyHomLinearEquiv N X' Y ((Tensor.dgFunctor N).mapK.map f ≫ g) =
      f ≫ homotopyHomLinearEquiv N X Y g := by
  refine Quotient.inductionOn₂ f g ?_
  intro f g
  exact congrArg (fun t ↦ t.toHomotopyClass)
    (compHomLinearEquiv_natural_left (N := N)
      (X := ⟨X.obj⟩) (X' := ⟨X'.obj⟩) (Y := ⟨Y.obj⟩) f g)

/-- Homotopy-category linear tensor-Hom currying is natural in the DG bimodule. -/
@[stacks 09LT "middle naturality of homotopy linear tensor-Hom currying"]
theorem homotopyHomLinearEquiv_natural_middle (f : N ⟶ N')
    (X : K R (DifferentialGradedModule.{u, v} A))
    (Y : K R (DifferentialGradedModule.{u, v} B))
    (g : (Tensor.dgFunctor N').mapK.obj X ⟶ Y) :
    homotopyHomLinearEquiv N X Y ((Tensor.sourceK f).app X ≫ g) =
      homotopyHomLinearEquiv N' X Y g ≫ (InternalHom.precompK f).app Y := by
  refine Quotient.inductionOn g ?_
  intro g
  exact congrArg (fun t ↦ t.toHomotopyClass)
    (compHomLinearEquiv_natural_middle f (⟨X.obj⟩ : Comp R _) (⟨Y.obj⟩ : Comp R _) g)

/-- Homotopy-category linear tensor-Hom uncurrying is natural in the DG bimodule. -/
@[stacks 09LT "middle naturality of homotopy linear tensor-Hom uncurrying"]
theorem homotopyHomLinearEquiv_symm_natural_middle (f : N ⟶ N')
    (X : K R (DifferentialGradedModule.{u, v} A))
    (Y : K R (DifferentialGradedModule.{u, v} B))
    (g : X ⟶ (internalHomDgFunctor N').mapK.obj Y) :
    (homotopyHomLinearEquiv N X Y).symm (g ≫ (InternalHom.precompK f).app Y) =
      (Tensor.sourceK f).app X ≫ (homotopyHomLinearEquiv N' X Y).symm g := by
  apply (homotopyHomLinearEquiv N X Y).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (homotopyHomLinearEquiv_natural_middle f X Y
      ((homotopyHomLinearEquiv N' X Y).symm g)).symm

namespace Homotopy

/-- Homotopy-category precomposition on internal Hom is the mate of the corresponding tensor
transformation in the DG bimodule parameter. -/
@[stacks 09LT "mate compatibility of homotopy DG tensor and internal Hom"]
theorem precomp_eq_conjugateEquiv (f : N ⟶ N') :
    InternalHom.precompK f =
      conjugateEquiv (homotopyAdjunction N') (homotopyAdjunction N)
        (Tensor.sourceK f) := by
  refine naturality_mate_eq (homotopyAdjunction N') (homotopyAdjunction N) (Tensor.sourceK f)
    (InternalHom.precompK f) ?_
  intro X Y g
  erw [homotopyAdjunction_homEquiv N X Y, homotopyAdjunction_homEquiv N' X Y]
  exact homotopyHomLinearEquiv_symm_natural_middle f X Y g

set_option maxHeartbeats 800000 in
/-- Homotopy tensor-Hom currying is natural in the differential graded bimodule parameter,
expressed through the bundled parameter functors. -/
@[stacks 09LT "parameter naturality of the homotopy DG tensor-Hom equivalence"]
theorem homEquiv_naturality_parameter {N N' : DifferentialGradedBimodule.{u, v, w, x} A B}
    (f : N ⟶ N')
    {M : K R (DifferentialGradedModule.{u, v} A)}
    {P : K R (DifferentialGradedModule.{u, v} B)}
    (g : ((Tensor.Homotopy.bimoduleFunctor (A := A) (B := B)).obj N').obj M ⟶ P) :
    (homotopyAdjunction N).homEquiv M P
        (((Tensor.Homotopy.bimoduleFunctor (A := A) (B := B)).map f).app M ≫ g) =
      (homotopyAdjunction N').homEquiv M P g ≫
        ((InternalHom.Homotopy.bimoduleFunctor (A := A) (B := B)).map f.op).app P := by
  erw [homotopyAdjunction_homEquiv, homotopyAdjunction_homEquiv]
  exact homotopyHomLinearEquiv_natural_middle f M P g

/-- Homotopy relative tensor and internal Hom form an adjunction parametrized by the differential
graded bimodule. -/
@[stacks 09LT "parametrized homotopy DG tensor-Hom adjunction"]
def parametrizedAdjunction :
    Tensor.Homotopy.bimoduleFunctor.{u, v, v, w, x} (A := A) (B := B) ⊣₂
      InternalHom.Homotopy.bimoduleFunctor.{u, v, w, x} (A := A) (B := B) :=
  ParametrizedAdjunction.mk'
    (fun N ↦ homotopyAdjunction N)
    (fun {N N'} f {M} {P} g ↦
      homEquiv_naturality_parameter (N := N) (N' := N') f (M := M) (P := P) g)

/-- The homotopy parametrized adjunction specializes to the fixed-bimodule tensor-Hom
adjunction. -/
@[simp, stacks 09LT "homotopy parametrized DG tensor-Hom adjunction at a bimodule"]
theorem parametrizedAdjunction_adj (N : DifferentialGradedBimodule.{u, v, w, x} A B) :
    (parametrizedAdjunction (A := A) (B := B)).adj N = homotopyAdjunction N := by
  rfl

end Homotopy

/-- Homotopy-category linear tensor-Hom currying is natural in the target DG module. -/
@[stacks 09LT "target naturality of homotopy linear tensor-Hom currying"]
theorem homotopyHomLinearEquiv_natural_target
    (X : K R (DifferentialGradedModule.{u, v} A))
    {Y Y' : K R (DifferentialGradedModule.{u, v} B)}
    (f : Y ⟶ Y') (g : (Tensor.dgFunctor N).mapK.obj X ⟶ Y) :
    homotopyHomLinearEquiv N X Y' (g ≫ f) =
      homotopyHomLinearEquiv N X Y g ≫
        (internalHomDgFunctor N).mapK.map f := by
  refine Quotient.inductionOn₂ f g ?_
  intro f g
  exact congrArg (fun t ↦ t.toHomotopyClass)
    (compHomLinearEquiv_natural_target (N := N) (⟨X.obj⟩ : Comp R _)
      (Y := ⟨Y.obj⟩) (Y' := ⟨Y'.obj⟩) f g)

/-- The DG tensor-Hom isomorphism induces an isomorphism on every degree of Hom-complex
cohomology. -/
@[stacks 09LN "DG tensor-Hom isomorphism on Hom-complex cohomology"]
noncomputable def homologyIso (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (M : DifferentialGradedModule.{u, v} A)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    (homComplex (Tensor.obj M N) P).homology k ≅
      (homComplex M (internalHom N P)).homology k :=
  HomologicalComplex.homologyMapIso (homComplexIso N M P) k

/-- The homology tensor-Hom isomorphism computes by the forward Hom-complex map. -/
@[simp, stacks 09LN "forward map of the homology tensor-Hom isomorphism"]
theorem homologyIso_hom (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (M : DifferentialGradedModule.{u, v} A)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    (homologyIso N M P k).hom =
      HomologicalComplex.homologyMap (homComplexIso N M P).hom k := by
  rfl

set_option maxHeartbeats 800000 in
/-- The inverse homology tensor-Hom isomorphism computes by the inverse Hom-complex map. -/
@[simp, stacks 09LN "inverse map of the homology tensor-Hom isomorphism"]
theorem homologyIso_inv (N : DifferentialGradedBimodule.{u, v, w, x} A B)
    (M : DifferentialGradedModule.{u, v} A)
    (P : DifferentialGradedModule.{u, v} B) (k : ℤ) :
    (homologyIso N M P k).inv =
      HomologicalComplex.homologyMap (homComplexIso N M P).inv k := by
  rfl

/-- Homology tensor-Hom currying is natural in the first DG module. -/
@[stacks 09LN "left naturality of homology tensor-Hom currying"]
theorem homologyIso_natural_left (f : CompHom M' M) (k : ℤ) :
    HomologicalComplex.homologyMap
          (HomComplex.precomp ((Tensor.dgFunctor N).mapCompHom f)) k ≫
        (homologyIso N M' P k).hom =
      (homologyIso N M P k).hom ≫
        HomologicalComplex.homologyMap (HomComplex.precomp f) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_natural_left (N := N) (M := M) (P := P) f)
  exact h

/-- Homology tensor-Hom currying is natural in the DG bimodule. -/
@[stacks 09LN "middle naturality of homology tensor-Hom currying"]
theorem homologyIso_natural_middle (f : N ⟶ N') (k : ℤ) :
    HomologicalComplex.homologyMap
          (HomComplex.precomp (homToCompHom (Tensor.mapBimodule M f))) k ≫
        (homologyIso N M P k).hom =
      (homologyIso N' M P k).hom ≫
        HomologicalComplex.homologyMap
          (HomComplex.postcomp (homToCompHom (InternalHom.precomp f P))) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_natural_middle (N := N) (M := M) (P := P) f)
  exact h

/-- Homology tensor-Hom currying is natural in the target DG module. -/
@[stacks 09LN "target naturality of homology tensor-Hom currying"]
theorem homologyIso_natural_target (f : CompHom P P') (k : ℤ) :
    HomologicalComplex.homologyMap (HomComplex.postcomp f) k ≫
        (homologyIso N M P' k).hom =
      (homologyIso N M P k).hom ≫
        HomologicalComplex.homologyMap
          (HomComplex.postcomp ((internalHomDgFunctor N).mapCompHom f)) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_natural_target (N := N) (M := M) (P := P) f)
  exact h

/-- Inverse homology tensor-Hom currying is natural in the first DG module. -/
@[stacks 09LN "left naturality of inverse homology tensor-Hom currying"]
theorem homologyIso_inv_natural_left (f : CompHom M' M) (k : ℤ) :
    HomologicalComplex.homologyMap (HomComplex.precomp f) k ≫
        (homologyIso N M' P k).inv =
      (homologyIso N M P k).inv ≫
        HomologicalComplex.homologyMap
          (HomComplex.precomp ((Tensor.dgFunctor N).mapCompHom f)) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_inv_natural_left (N := N) (M := M) (P := P) f)
  exact h

/-- Inverse homology tensor-Hom currying is natural in the DG bimodule. -/
@[stacks 09LN "middle naturality of inverse homology tensor-Hom currying"]
theorem homologyIso_inv_natural_middle (f : N ⟶ N') (k : ℤ) :
    HomologicalComplex.homologyMap
          (HomComplex.postcomp (homToCompHom (InternalHom.precomp f P))) k ≫
        (homologyIso N M P k).inv =
      (homologyIso N' M P k).inv ≫
        HomologicalComplex.homologyMap
          (HomComplex.precomp (homToCompHom (Tensor.mapBimodule M f))) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_inv_natural_middle (N := N) (M := M) (P := P) f)
  exact h

/-- Inverse homology tensor-Hom currying is natural in the target DG module. -/
@[stacks 09LN "target naturality of inverse homology tensor-Hom currying"]
theorem homologyIso_inv_natural_target (f : CompHom P P') (k : ℤ) :
    HomologicalComplex.homologyMap
          (HomComplex.postcomp ((internalHomDgFunctor N).mapCompHom f)) k ≫
        (homologyIso N M P' k).inv =
      (homologyIso N M P k).inv ≫
        HomologicalComplex.homologyMap (HomComplex.postcomp f) k := by
  have h := naturality_map_square
    (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℤ) k)
    (homComplexIso_inv_natural_target (N := N) (M := M) (P := P) f)
  exact h

end DifferentialGradedBimodule.TensorHom
