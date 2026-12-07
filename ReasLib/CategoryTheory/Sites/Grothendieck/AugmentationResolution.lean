module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationAbelian

/-!
# Augmented alternating-face resolutions on fiberwise simplicial sites
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

section SimplexSum

variable {A : Type*} [Category* A] (m : SimplexCategory) (M : A)
variable [∀ n : SimplexCategory, HasColimitsOfShape (Discrete (n ⟶ m)) A]

/-- Copies of `M` indexed by the simplices of the standard simplex `m`.
All operators are the actual coproduct maps induced by precomposition. -/
def simplexSum : SimplicialObject A where
  obj n := ∐ fun _ : n.unop ⟶ m => M
  map f := Sigma.map' (fun φ => f.unop ≫ φ) (fun _ => 𝟙 M)
  map_id n := by
    apply Sigma.hom_ext
    intro φ
    simp
  map_comp f g := by
    apply Sigma.hom_ext
    intro φ
    simp [Category.assoc]

/-- The augmentation folds all the summands by the identity of `M`. -/
def simplexSumAugmented : SimplicialObject.Augmented A where
  left := simplexSum m M
  right := M
  hom :=
    { app := fun _ => Sigma.desc (fun _ => 𝟙 M)
      naturality := by
        intro n k f
        change Sigma.map' (fun φ : n.unop ⟶ m => f.unop ≫ φ) (fun _ => 𝟙 M) ≫
          Sigma.desc (fun _ => 𝟙 M) = Sigma.desc (fun _ => 𝟙 M) ≫ 𝟙 M
        apply Sigma.hom_ext
        intro φ
        simp only [simplexSum, Sigma.ι_comp_map'_assoc, Category.id_comp,
          Sigma.ι_desc, Sigma.ι_desc_assoc, Category.comp_id] }

set_option backward.isDefEq.respectTransparency false in
/-- The simplex sum has the usual contraction towards the initial vertex.
In particular the degree `-1` map is the initial-vertex coproduct inclusion. -/
def simplexSumExtraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy (simplexSumAugmented m M) where
  s' := Sigma.ι (fun _ : ⦋0⦌ ⟶ m => M)
    (SimplexCategory.Hom.mk (OrderHom.const _ 0))
  s n := Sigma.map' (fun φ : ⦋n⦌ ⟶ m => SSet.Augmented.StandardSimplex.shift φ)
    (fun _ => 𝟙 M)
  s'_comp_ε := by simp [simplexSumAugmented]
  s₀_comp_δ₁ := by
    apply Sigma.hom_ext
    intro φ
    simp only [simplexSumAugmented, simplexSum, SimplicialObject.δ,
      Category.assoc, Sigma.ι_comp_map'_assoc, Category.id_comp,
      Sigma.ι_comp_map', Sigma.ι_desc_assoc]
    congr 1
    apply SimplexCategory.Hom.ext
    ext j
    fin_cases j
    rfl
  s_comp_δ₀ n := by
    apply Sigma.hom_ext
    intro φ
    simp only [simplexSumAugmented, simplexSum, SimplicialObject.δ,
      Category.assoc, Sigma.ι_comp_map'_assoc, Category.id_comp,
      Sigma.ι_comp_map', Category.comp_id]
    congr 1
    apply SimplexCategory.Hom.ext
    ext j
    rfl
  s_comp_δ n i := by
    apply Sigma.hom_ext
    intro φ
    simp only [simplexSumAugmented, simplexSum, SimplicialObject.δ,
      Category.assoc, Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map']
    congr 1
    apply SimplexCategory.Hom.ext
    ext j
    cases j using Fin.cases <;> simp [SimplexCategory.δ]
  s_comp_σ n i := by
    apply Sigma.hom_ext
    intro φ
    simp only [simplexSumAugmented, simplexSum, SimplicialObject.σ,
      Category.assoc, Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_map']
    congr 1
    apply SimplexCategory.Hom.ext
    ext j
    cases j using Fin.cases <;> simp [SimplexCategory.σ]

end SimplexSum

section Detection

variable {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of an augmented alternating-face complex can equally be checked
on the map to the alternating-face complex of its constant augmentation. -/
theorem augmentation_quasiIso_iff_hom
    [CategoryWithHomology A] (X : SimplicialObject.Augmented A) :
    QuasiIso (AlternatingFaceMapComplex.ε.app X) ↔
      QuasiIso ((alternatingFaceMapComplex A).map X.hom) := by
  let Y := SimplicialObject.Augmented.const.obj X.right
  haveI : QuasiIso (AlternatingFaceMapComplex.ε.app Y) :=
    (SimplicialObject.Augmented.ExtraDegeneracy.const X.right).homotopyEquiv.quasiIso_hom
  have h : (alternatingFaceMapComplex A).map X.hom ≫
      AlternatingFaceMapComplex.ε.app Y = AlternatingFaceMapComplex.ε.app X := by
    apply HomologicalComplex.to_single_hom_ext
    simp [Y]
  rw [← h]
  exact quasiIso_iff_comp_right _ _

set_option backward.isDefEq.respectTransparency false in
/-- A contraction after any coefficient functor proves the corresponding
alternating-face map to the constant object is a quasi-isomorphism. -/
theorem quasiIso_hom_of_map_extraDegeneracy
    [CategoryWithHomology A] {B : Type*} [Category* B]
    (X : SimplicialObject.Augmented B) (T : B ⥤ A)
    (ed : SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj T).obj X)) :
    QuasiIso ((alternatingFaceMapComplex A).map (whiskerRight X.hom T)) := by
  have h := (augmentation_quasiIso_iff_hom _).mp ed.homotopyEquiv.quasiIso_hom
  change QuasiIso ((alternatingFaceMapComplex A).map
    (whiskerRight X.hom T ≫ (Functor.constComp _ _ _).hom)) at h
  rw [Functor.map_comp] at h
  haveI := h
  exact quasiIso_of_comp_right
    ((alternatingFaceMapComplex A).map (whiskerRight X.hom T))
    ((alternatingFaceMapComplex A).map (Functor.constComp _ _ T).hom)

variable {C : Type*} [Category* C] (L : GrothendieckTopology C)
variable [HasSheafify L AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise quasi-isomorphisms of alternating-face complexes give
quasi-isomorphisms of sheaves. Sheafification is exact; its counit identifies
the result with the original sheaf complex. -/
theorem alternatingFaceMap_quasiIso_of_sections
    {X Y : SimplicialObject (Sheaf L AddCommGrpCat.{w})} (f : X ⟶ Y)
    (hf : ∀ U : Cᵒᵖ, QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{w}).map
      (whiskerRight f (sheafToPresheaf L AddCommGrpCat.{w} ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U)))) :
    QuasiIso ((alternatingFaceMapComplex _).map f) := by
  let S := sheafToPresheaf L AddCommGrpCat.{w}
  let P := presheafToSheaf L AddCommGrpCat.{w}
  haveI h : QuasiIso ((alternatingFaceMapComplex _).map (whiskerRight f S)) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    change QuasiIso ((alternatingFaceMapComplex _ ⋙
      ((evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U).mapHomologicalComplex _).map
        (whiskerRight f S))
    rw [map_alternatingFaceMapComplex]
    exact hf U
  have hP : QuasiIso ((alternatingFaceMapComplex _ ⋙
      P.mapHomologicalComplex _).map (whiskerRight f S)) := by
    exact inferInstanceAs (QuasiIso ((P.mapHomologicalComplex _).map
      ((alternatingFaceMapComplex _).map (whiskerRight f S))))
  rw [map_alternatingFaceMapComplex] at hP
  let eX : X ⋙ (S ⋙ P) ≅ X :=
    isoWhiskerLeft X (asIso (sheafificationAdjunction L AddCommGrpCat.{w}).counit) ≪≫
      Functor.rightUnitor X
  let eY : Y ⋙ (S ⋙ P) ≅ Y :=
    isoWhiskerLeft Y (asIso (sheafificationAdjunction L AddCommGrpCat.{w}).counit) ≪≫
      Functor.rightUnitor Y
  have comm : (alternatingFaceMapComplex _).map (whiskerRight f (S ⋙ P)) ≫
        (alternatingFaceMapComplex _).map eY.hom =
      (alternatingFaceMapComplex _).map eX.hom ≫
        (alternatingFaceMapComplex _).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply NatTrans.ext
    funext n
    change P.map (S.map (f.app n)) ≫
        ((sheafificationAdjunction L AddCommGrpCat.{w}).counit.app (Y.obj n) ≫ 𝟙 _) =
      ((sheafificationAdjunction L AddCommGrpCat.{w}).counit.app (X.obj n) ≫ 𝟙 _) ≫
        f.app n
    simpa only [S, P, Functor.comp_map, Functor.id_map, Category.comp_id] using
      (sheafificationAdjunction L AddCommGrpCat.{w}).counit.naturality (f.app n)
  haveI : QuasiIso ((alternatingFaceMapComplex _).map (whiskerRight f (S ⋙ P))) := hP
  haveI : QuasiIso ((alternatingFaceMapComplex _).map eX.hom ≫
      (alternatingFaceMapComplex _).map f) := by
    rw [← comm]
    infer_instance
  exact quasiIso_of_comp_left ((alternatingFaceMapComplex _).map eX.hom)
    ((alternatingFaceMapComplex _).map f)

end Detection

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)
variable [IsFiberwiseSite F J]
variable [IsAugmentation F J K u0]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable (G : Sheaf K.toGrothendieck AddCommGrpCat.{w})

/-- The structure map `g_{m!}(a_m⁻¹ G) ⟶ g_{n!}(a_n⁻¹ G)` induced by a fiberwise simplex operator
`φ : n ⟶ m`. -/
def fiberLowerShriekInverseImage_map {n m : SimplexCategory} (φ : n ⟶ m) :
    (fiberAbelianLowerShriek F J m).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ⟶
    (fiberAbelianLowerShriek F J n).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G) :=
  ((fiberAbelianLowerShriek_adjunction F J m).homEquiv
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G)
      ((fiberAbelianLowerShriek F J n).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G))).symm
    ((IsAugmentation.abelianStageInverseImage_comp F J K u0 φ).inv.app G ≫
      fiberAbelianLowerShriek_component F J φ
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G))

/-- Identity simplex operators induce identity structure maps. -/
theorem fiberLowerShriekInverseImage_map_id (n : SimplexCategory) :
    fiberLowerShriekInverseImage_map F J K u0 G (𝟙 n) =
      𝟙 ((fiberAbelianLowerShriek F J n).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G)) := sorry

/-- Structure maps of `n ↦ g_{n!}(a_n⁻¹ G)` are functorial in fiberwise simplex operators. -/
theorem fiberLowerShriekInverseImage_map_comp {l n m : SimplexCategory}
    (ψ : l ⟶ n) (φ : n ⟶ m) :
    fiberLowerShriekInverseImage_map F J K u0 G (ψ ≫ φ) =
      fiberLowerShriekInverseImage_map F J K u0 G φ ≫
        fiberLowerShriekInverseImage_map F J K u0 G ψ := sorry

/-- The simplicial abelian sheaf `n ↦ g_{n!}(a_n⁻¹ G)` on the total fiberwise site. -/
def fiberLowerShriekInverseImage :
    SimplicialObject (Sheaf (topology F J) AddCommGrpCat.{w}) where
  obj n :=
    (fiberAbelianLowerShriek F J n.unop).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 n.unop).obj G)
  map f := fiberLowerShriekInverseImage_map F J K u0 G f.unop
  map_id n := fiberLowerShriekInverseImage_map_id F J K u0 G n.unop
  map_comp f g := fiberLowerShriekInverseImage_map_comp F J K u0 G g.unop f.unop

/-- The value of `fiberLowerShriekInverseImage` at `n` is `g_{n!}(a_n⁻¹ G)`. -/
theorem fiberLowerShriekInverseImage_obj (n : SimplexCategory) :
    (fiberLowerShriekInverseImage F J K u0 G).obj (op n) =
      (fiberAbelianLowerShriek F J n).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G) := rfl

/-- The face map `d_i : g_{(n+1)!}(a_{n+1}⁻¹ G) ⟶ g_{n!}(a_n⁻¹ G)`. -/
def fiberInverseImageFace (n : ℕ) (i : Fin (n + 2)) :
    (fiberLowerShriekInverseImage F J K u0 G).obj (op ⦋n + 1⦌) ⟶
      (fiberLowerShriekInverseImage F J K u0 G).obj (op ⦋n⦌) :=
  (fiberLowerShriekInverseImage F J K u0 G).δ i

/-- The component of the fiberwise augmentation `g_{n!}(a_n⁻¹ G) ⟶ a⁻¹ G` at a simplex `n`. -/
def fiberInverseImageAugmented_hom_app (n : SimplexCategoryᵒᵖ) :
    (fiberLowerShriekInverseImage F J K u0 G).obj n ⟶
      (IsAugmentation.abelianInverseImage F J K u0).obj G :=
  ((fiberAbelianLowerShriek_adjunction F J n.unop).homEquiv
      ((IsAugmentation.abelianStageInverseImage F J K u0 n.unop).obj G)
      ((IsAugmentation.abelianInverseImage F J K u0).obj G)).symm
    (IsAugmentation.restrictAbelianInverseImageIso F J K u0 G n.unop).inv

/-- Naturality of the degreewise fiberwise augmentation `g_{n!}(a_n⁻¹ G) ⟶ a⁻¹ G`. -/
private theorem fiberInverseImageAugmented_hom_naturality :
    ∀ ⦃n m : SimplexCategoryᵒᵖ⦄ (f : n ⟶ m),
      (fiberLowerShriekInverseImage F J K u0 G).map f ≫
          fiberInverseImageAugmented_hom_app F J K u0 G m =
        fiberInverseImageAugmented_hom_app F J K u0 G n ≫
          ((SimplicialObject.const _).obj
            ((IsAugmentation.abelianInverseImage F J K u0).obj G)).map f := sorry

/-- The natural transformation `n ↦ g_{n!}(a_n⁻¹ G) ⟶ const (a⁻¹ G)`. -/
def fiberInverseImageAugmented_hom :
    fiberLowerShriekInverseImage F J K u0 G ⟶
      (SimplicialObject.const _).obj
        ((IsAugmentation.abelianInverseImage F J K u0).obj G) where
  app := fiberInverseImageAugmented_hom_app F J K u0 G
  naturality := fiberInverseImageAugmented_hom_naturality F J K u0 G

/-- The augmented simplicial object of `g_{n!}(a_n⁻¹ G)` over `a⁻¹ G`. -/
def fiberInverseImageAugmented :
    SimplicialObject.Augmented (Sheaf (topology F J) AddCommGrpCat.{w}) where
  left := fiberLowerShriekInverseImage F J K u0 G
  right := (IsAugmentation.abelianInverseImage F J K u0).obj G
  hom := fiberInverseImageAugmented_hom F J K u0 G

variable [HasSheafify (topology F J) AddCommGrpCat.{w}]

/-- The alternating-face chain complex `… → g_{2!}(a_2⁻¹ G) → g_{1!}(a_1⁻¹ G) → g_{0!}(a_0⁻¹ G)`. -/
abbrev fiberInverseImageComplex :
    ChainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℕ :=
  (alternatingFaceMapComplex _).obj
    (SimplicialObject.Augmented.drop.obj (fiberInverseImageAugmented F J K u0 G))

/-- Degree `n` of `fiberInverseImageComplex` is the abelian sheaf `g_{n!}(a_n⁻¹ G)`. -/
theorem fiberInverseImageComplex_X (n : ℕ) :
    (fiberInverseImageComplex F J K u0 G).X n =
      (fiberAbelianLowerShriek F J ⦋n⦌).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 ⦋n⦌).obj G) := rfl

/-- Differentials of `fiberInverseImageComplex` are the alternating sums of face maps. -/
theorem fiberInverseImageComplex_d_eq (n : ℕ) :
    (fiberInverseImageComplex F J K u0 G).d (n + 1) n =
      ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • fiberInverseImageFace F J K u0 G n i := by
  exact AlternatingFaceMapComplex.obj_d_eq (fiberLowerShriekInverseImage F J K u0 G) n

/-- The actual degreewise decomposition after restriction to stage `m`.
The source is the sum of copies of `a_m⁻¹ G` indexed by simplex maps `n ⟶ m`.
The forward map uses the inverse of the augmentation transition isomorphism on
each summand, followed by the prescribed `componentBiproductHom`. Only the inverse
of that prescribed comparison uses the named D1 certificate. -/
def fiberInverseImageStageSumIso (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (∐ fun _ : n ⟶ m =>
      (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ≅
      (fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberLowerShriekInverseImage F J K u0 G).obj (op n)) :=
  (Sigma.mapIso (fun φ : n ⟶ m =>
    ((IsAugmentation.abelianStageInverseImage_comp F J K u0 φ).app G).symm)) ≪≫
    (fiberAbelianLowerShriek_componentBiproductIso F J n m).app
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G)

set_option backward.isDefEq.respectTransparency false in
/-- Each summand of the actual stage decomposition is the specified component map,
with coefficients transported by the augmentation transition isomorphism. -/
theorem fiberInverseImageStageSumIso_ι (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] (φ : n ⟶ m) :
    Sigma.ι (fun _ : n ⟶ m =>
        (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) φ ≫
      (fiberInverseImageStageSumIso F J K u0 G n m).hom =
    (IsAugmentation.abelianStageInverseImage_comp F J K u0 φ).inv.app G ≫
      fiberAbelianLowerShriek_component F J φ
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G) := by
  simp only [fiberInverseImageStageSumIso, Iso.trans_hom,
    Sigma.ι_mapIso_hom_assoc, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    fiberAbelianLowerShriek_componentBiproductIso_hom_app]
  exact congrArg
    (fun k => (IsAugmentation.abelianStageInverseImage_comp F J K u0 φ).inv.app G ≫ k)
    (fiberAbelianLowerShriek_componentBiproduct_ι F J n m
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj G) φ)


set_option backward.isDefEq.respectTransparency false in
/-- The prescribed summand is the adjunct of the actual simplicial structure map.
This connects the component comparison to the existing structure maps, rather
than postulating a second decomposition. -/
theorem fiberInverseImageStageSumIso_ι_eq_unit (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] (φ : n ⟶ m) :
    Sigma.ι (fun _ : n ⟶ m =>
        (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) φ ≫
      (fiberInverseImageStageSumIso F J K u0 G n m).hom =
    (fiberAbelianLowerShriek_adjunction F J m).unit.app
        ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ≫
      (fiberRestrict F J AddCommGrpCat.{w} m).map
        (fiberLowerShriekInverseImage_map F J K u0 G φ) := by
  rw [fiberInverseImageStageSumIso_ι]
  exact ((fiberAbelianLowerShriek_adjunction F J m).homEquiv _ _).apply_symm_apply _ |>.symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an actual structure map gives precomposition on simplex indices. -/
theorem fiberInverseImageStageSumIso_naturality
    {l n : SimplexCategory} (ψ : l ⟶ n) (m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})]
    [HasColimitsOfShape (Discrete (l ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (fiberInverseImageStageSumIso F J K u0 G n m).hom ≫
        (fiberRestrict F J AddCommGrpCat.{w} m).map
          (fiberLowerShriekInverseImage_map F J K u0 G ψ) =
      Sigma.map' (fun φ : n ⟶ m => ψ ≫ φ) (fun _ => 𝟙 _) ≫
        (fiberInverseImageStageSumIso F J K u0 G l m).hom := by
  apply Sigma.hom_ext
  intro φ
  rw [← Category.assoc, fiberInverseImageStageSumIso_ι_eq_unit, Category.assoc,
    ← Functor.map_comp, ← fiberLowerShriekInverseImage_map_comp]
  rw [Sigma.ι_comp_map'_assoc, Category.id_comp,
    fiberInverseImageStageSumIso_ι_eq_unit]

set_option backward.isDefEq.respectTransparency false in
/-- The actual augmentation folds the simplex summands, with the prescribed
identity-on-sections identification of its target. -/
theorem fiberInverseImageStageSumIso_augmentation (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (fiberInverseImageStageSumIso F J K u0 G n m).hom ≫
        (fiberRestrict F J AddCommGrpCat.{w} m).map
          (fiberInverseImageAugmented_hom_app F J K u0 G (op n)) =
      Sigma.desc (fun _ : n ⟶ m => 𝟙 _) ≫
        (IsAugmentation.restrictAbelianInverseImageIso F J K u0 G m).inv := by
  apply Sigma.hom_ext
  intro φ
  rw [← Category.assoc, fiberInverseImageStageSumIso_ι_eq_unit, Category.assoc,
    ← Functor.map_comp]
  have h := (fiberInverseImageAugmented_hom F J K u0 G).naturality φ.op
  change fiberLowerShriekInverseImage_map F J K u0 G φ ≫
      fiberInverseImageAugmented_hom_app F J K u0 G (op n) =
    fiberInverseImageAugmented_hom_app F J K u0 G (op m) ≫ 𝟙 _ at h
  rw [h, Category.comp_id]
  simpa only [Category.assoc, Sigma.ι_desc_assoc, Category.id_comp,
    fiberInverseImageAugmented_hom_app, Adjunction.homEquiv_unit] using
    ((fiberAbelianLowerShriek_adjunction F J m).homEquiv _ _).apply_symm_apply
      (IsAugmentation.restrictAbelianInverseImageIso F J K u0 G m).inv

section Stage

variable (m : SimplexCategory)
variable [∀ n : SimplexCategory, HasColimitsOfShape (Discrete (n ⟶ m))
  (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})]

set_option backward.isDefEq.respectTransparency false in
/-- The specified degreewise comparison assembles into a simplicial isomorphism. -/
def fiberInverseImageStageSimplicialIso :
    simplexSum m ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ≅
      fiberLowerShriekInverseImage F J K u0 G ⋙ fiberRestrict F J AddCommGrpCat.{w} m :=
  NatIso.ofComponents (fun n => fiberInverseImageStageSumIso F J K u0 G n.unop m)
    (fun f => (fiberInverseImageStageSumIso_naturality F J K u0 G f.unop m).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The actual restricted augmentation, including its degree `-1` term, is the
augmented simplex sum. Both directions come from the specified comparisons. -/
def fiberInverseImageStageAugmentedIso :
    simplexSumAugmented m ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) ≅
      ((SimplicialObject.Augmented.whiskering _ _).obj
        (fiberRestrict F J AddCommGrpCat.{w} m)).obj
          (fiberInverseImageAugmented F J K u0 G) :=
  Comma.isoMk (fiberInverseImageStageSimplicialIso F J K u0 G m)
    (IsAugmentation.restrictAbelianInverseImageIso F J K u0 G m).symm (by
      apply NatTrans.ext
      funext n
      change (fiberInverseImageStageSumIso F J K u0 G n.unop m).hom ≫
          ((fiberRestrict F J AddCommGrpCat.{w} m).map
            (fiberInverseImageAugmented_hom_app F J K u0 G n) ≫ 𝟙 _) = _
      rw [Category.comp_id]
      exact fiberInverseImageStageSumIso_augmentation F J K u0 G n.unop m)

/-- A contraction of the actual restricted augmented object, transported along
the specified component comparison. No existence or arbitrary isomorphism is used. -/
def fiberInverseImageStageExtraDegeneracy :
    SimplicialObject.Augmented.ExtraDegeneracy
      (((SimplicialObject.Augmented.whiskering _ _).obj
        (fiberRestrict F J AddCommGrpCat.{w} m)).obj
          (fiberInverseImageAugmented F J K u0 G)) :=
  SimplicialObject.Augmented.ExtraDegeneracy.ofIso
    (fiberInverseImageStageAugmentedIso F J K u0 G m)
    (simplexSumExtraDegeneracy m
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G))

/-- The actual restricted chain complex is the alternating-face complex of
the simplex-indexed direct sums. The chain map comes from the specified
component comparison and the already checked face compatibility. -/
def fiberInverseImageStageComplexIso :
    (alternatingFaceMapComplex _).obj
        (simplexSum m ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G)) ≅
      ((fiberRestrict F J AddCommGrpCat.{w} m).mapHomologicalComplex _).obj
        (fiberInverseImageComplex F J K u0 G) :=
  (alternatingFaceMapComplex _).mapIso
      (fiberInverseImageStageSimplicialIso F J K u0 G m) ≪≫
    (eqToIso (Functor.congr_obj
      (map_alternatingFaceMapComplex (fiberRestrict F J AddCommGrpCat.{w} m))
      (fiberLowerShriekInverseImage F J K u0 G))).symm

local instance : HasZeroObject (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w}) :=
  hasZeroObject_of_hasTerminal_object

/-- The contraction is a homotopy equivalence of the actual restricted
alternating-face complex with its augmented term in degree zero. -/
def fiberInverseImageStageHomotopyEquiv :
    HomotopyEquiv
      ((alternatingFaceMapComplex _).obj
        (fiberLowerShriekInverseImage F J K u0 G ⋙ fiberRestrict F J AddCommGrpCat.{w} m))
      ((ChainComplex.single₀ _).obj
        ((fiberRestrict F J AddCommGrpCat.{w} m).obj
          ((IsAugmentation.abelianInverseImage F J K u0).obj G))) :=
  (fiberInverseImageStageExtraDegeneracy F J K u0 G m).homotopyEquiv

end Stage

/-- Adjoin the initial vertex of `m` on the simplex-indexed direct sums, and
transport this operator to the actual restricted resolution. This defines the
operator without assuming any compatibility with the faces of the resolution. -/
def fiberInverseImageStageCone (n : ℕ) (m : SimplexCategory)
    [HasColimitsOfShape (Discrete (⦋n⦌ ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})]
    [HasColimitsOfShape (Discrete (⦋n + 1⦌ ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberInverseImageComplex F J K u0 G).X n) ⟶
      (fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberInverseImageComplex F J K u0 G).X (n + 1)) :=
  (fiberInverseImageStageSumIso F J K u0 G ⦋n⦌ m).inv ≫
    Sigma.map' (fun φ : ⦋n⦌ ⟶ m => SSet.Augmented.StandardSimplex.shift φ)
      (fun _ => 𝟙 ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj G)) ≫
    (fiberInverseImageStageSumIso F J K u0 G ⦋n + 1⦌ m).hom

set_option backward.isDefEq.respectTransparency false in
/-- In the specified stage coordinates, the cone sends the `φ` summand to the
summand obtained by adjoining the initial vertex, with identity coefficient map. -/
theorem fiberInverseImageStageCone_ι (n : ℕ) (m : SimplexCategory)
    [HasColimitsOfShape (Discrete (⦋n⦌ ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})]
    [HasColimitsOfShape (Discrete (⦋n + 1⦌ ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] (φ : ⦋n⦌ ⟶ m) :
    Sigma.ι (fun _ : ⦋n⦌ ⟶ m =>
        (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G) φ ≫
      (fiberInverseImageStageSumIso F J K u0 G ⦋n⦌ m).hom ≫
        fiberInverseImageStageCone F J K u0 G n m =
    Sigma.ι (fun _ : ⦋n + 1⦌ ⟶ m =>
        (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G)
      (SSet.Augmented.StandardSimplex.shift φ) ≫
        (fiberInverseImageStageSumIso F J K u0 G ⦋n + 1⦌ m).hom := by
  simp only [fiberInverseImageStageCone, Category.assoc, Iso.hom_inv_id_assoc,
    Sigma.ι_comp_map'_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The contraction of the actual augmented object uses the previously
constructed, explicitly specified cone operators. -/
theorem fiberInverseImageStageExtraDegeneracy_s (n : ℕ) (m : SimplexCategory)
    [∀ k : SimplexCategory, HasColimitsOfShape (Discrete (k ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (fiberInverseImageStageExtraDegeneracy F J K u0 G m).s n =
      fiberInverseImageStageCone F J K u0 G n m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- In degree `-1`, the section chooses the initial vertex, transports by the
specified direct-sum comparison, and uses the identity-on-sections target iso. -/
theorem fiberInverseImageStageExtraDegeneracy_section (m : SimplexCategory)
    [∀ k : SimplexCategory, HasColimitsOfShape (Discrete (k ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w})] :
    (fiberInverseImageStageExtraDegeneracy F J K u0 G m).s' =
      (IsAugmentation.restrictAbelianInverseImageIso F J K u0 G m).hom ≫
        Sigma.ι (fun _ : ⦋0⦌ ⟶ m =>
          (IsAugmentation.abelianStageInverseImage F J K u0 m).obj G)
          (SimplexCategory.Hom.mk (OrderHom.const _ 0)) ≫
        (fiberInverseImageStageSumIso F J K u0 G ⦋0⦌ m).hom := rfl

/-- The canonical chain-map augmentation from `fiberInverseImageComplex` to `a⁻¹ G` concentrated
in degree zero. -/
def fiberInverseImageAugmentation :
    fiberInverseImageComplex F J K u0 G ⟶
      (ChainComplex.single₀ _).obj
        ((IsAugmentation.abelianInverseImage F J K u0).obj G) :=
  AlternatingFaceMapComplex.ε.app (fiberInverseImageAugmented F J K u0 G)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical augmentation of the fiberwise alternating-face complex of abelian inverse images
is a quasi-isomorphism. -/
instance fiberInverseImageAugmentation_quasiIso :
    QuasiIso
      (fiberInverseImageAugmentation F J K u0 G :
        fiberInverseImageComplex F J K u0 G ⟶
          (ChainComplex.single₀ _).obj
            ((IsAugmentation.abelianInverseImage F J K u0).obj G)) := by
  apply (augmentation_quasiIso_iff_hom (fiberInverseImageAugmented F J K u0 G)).mpr
  apply alternatingFaceMap_quasiIso_of_sections
  intro U
  let m := U.unop.base.unop
  let T := sheafToPresheaf (J (op m)).toGrothendieck AddCommGrpCat.{w} ⋙
    (evaluation (F.obj (op m))ᵒᵖ AddCommGrpCat.{w}).obj (op U.unop.fiber)
  letI : ∀ n : SimplexCategory, HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w}) := fun n =>
    Sheaf.instHasColimitsOfShape
  let X := (((SimplicialObject.Augmented.whiskering _ _).obj
      (fiberRestrict F J AddCommGrpCat.{w} m)).obj
        (fiberInverseImageAugmented F J K u0 G))
  let ed := (fiberInverseImageStageExtraDegeneracy F J K u0 G m).map T
  have h : QuasiIso ((alternatingFaceMapComplex _).map (whiskerRight X.hom T)) :=
    quasiIso_hom_of_map_extraDegeneracy X T ed
  convert h using 1 <;> congr 1 <;> ext n <;> simp [X, ed, T, m]

end CategoryTheory.Grothendieck
