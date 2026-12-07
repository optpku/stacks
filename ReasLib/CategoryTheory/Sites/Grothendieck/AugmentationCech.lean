module

public import Mathlib.Algebra.Homology.Embedding.Connect
public import Mathlib.Algebra.Homology.Single
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationAbelian
public import ReasLib.CategoryTheory.Sites.Grothendieck.AugmentationResolution
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Augmentation Čech cochains of abelian sheaves

Stage direct images and restriction-induced transitions form a cosimplicial sheaf.
Its alternating-coface complex extends to an integer-indexed cochain with the
equalizer direct image in degree `-1`.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable {D : Type u} [Category.{v} D] (K : Precoverage D)
variable (u0 : F.obj (op ⦋0⦌) ⥤ D)
variable [K.IsSite]
variable [IsFiberwiseSite F J]
variable [IsAugmentation F J K u0]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify K.toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (n : SimplexCategory) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    (IsAugmentation.stageFunctor F u0 n).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [HasEqualizers (Sheaf K.toGrothendieck AddCommGrpCat.{w})]

/-- Stage direct image `a_{n,*}` of abelian sheaves, i.e. cocontinuous sheaf
pushforward along the common composite `u_n`. -/
def IsAugmentation.abelianStagePushforward (n : SimplexCategory) :
    Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf K.toGrothendieck AddCommGrpCat.{w} :=
  (IsAugmentation.stageFunctor F u0 n).sheafPushforwardCocontinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck K.toGrothendieck

/-- `abelianStagePushforward n` is cocontinuous sheaf pushforward along `u_n`. -/
theorem IsAugmentation.abelianStagePushforward_eq (n : SimplexCategory) :
    IsAugmentation.abelianStagePushforward F J K u0 n =
      (IsAugmentation.stageFunctor F u0 n).sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck K.toGrothendieck := rfl

/-- Adjunction `a_n⁻¹ ⊣ a_{n,*}` on abelian sheaves in the fiberwise case. -/
def IsAugmentation.abelianStagePushforward_adjunction (n : SimplexCategory) :
    IsAugmentation.abelianStageInverseImage F J K u0 n ⊣
      IsAugmentation.abelianStagePushforward F J K u0 n :=
  ((IsAugmentation.stageFunctor F u0 n).op.ranAdjunction AddCommGrpCat.{w} |>.comp
      (sheafificationAdjunction ((J (op n)).toGrothendieck) AddCommGrpCat.{w})).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf K.toGrothendieck AddCommGrpCat.{w})
    (Functor.FullyFaithful.id _) (Iso.refl _)
    ((IsAugmentation.stageFunctor F u0 n).sheafPushforwardCocontinuousCompSheafToPresheafIso
      AddCommGrpCat.{w} ((J (op n)).toGrothendieck) K.toGrothendieck).symm

/-- The composite stage/lower-shriek adjunction.  Its left adjoint sends a test
sheaf `A` to `g_{n!}(a_n⁻¹ A)`; no resolution or exactness assumption is needed. -/
def IsAugmentation.abelianStageLowerShriekAdjunction (n : SimplexCategory) :
    IsAugmentation.abelianStageInverseImage F J K u0 n ⋙
        fiberAbelianLowerShriek F J n ⊣
      fiberRestrict F J AddCommGrpCat.{w} n ⋙
        IsAugmentation.abelianStagePushforward F J K u0 n :=
  (IsAugmentation.abelianStagePushforward_adjunction F J K u0 n).comp
    (fiberAbelianLowerShriek_adjunction F J n)

/-- Stagewise Yoneda correspondence used to apply `Hom(-, G)` to the
augmentation resolution. -/
def fiberStageLowerShriekHomEquiv (n : SimplexCategory)
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((fiberAbelianLowerShriek F J n).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj A) ⟶ G) ≃
      (A ⟶ (IsAugmentation.abelianStagePushforward F J K u0 n).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G)) :=
  (IsAugmentation.abelianStageLowerShriekAdjunction F J K u0 n).homEquiv A G

/-- The stage correspondence respects the abelian group structures on Hom.
Additivity follows from the right adjoint preserving finite products. -/
def fiberStageLowerShriekHomAddEquiv (n : SimplexCategory)
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((fiberAbelianLowerShriek F J n).obj
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj A) ⟶ G) ≃+
      (A ⟶ (IsAugmentation.abelianStagePushforward F J K u0 n).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G)) := by
  let adj := IsAugmentation.abelianStageLowerShriekAdjunction F J K u0 n
  letI := adj.isRightAdjoint
  letI : (fiberRestrict F J AddCommGrpCat.{w} n ⋙
      IsAugmentation.abelianStagePushforward F J K u0 n).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI := adj.left_adjoint_additive
  exact adj.homAddEquiv A G

@[simp]
theorem fiberStageLowerShriekHomAddEquiv_apply (n : SimplexCategory)
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (f : (fiberAbelianLowerShriek F J n).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj A) ⟶ G) :
    fiberStageLowerShriekHomAddEquiv F J K u0 n A G f =
      fiberStageLowerShriekHomEquiv F J K u0 n A G f := rfl

/-- The first adjunction step for an actual resolution operator. The formula
exposes the inverse-image comparison and the prescribed lower-shriek component;
it does not redefine the Čech transition map. -/
theorem fiberStageLowerShriekHomEquiv_map
    {m n : SimplexCategory} (φ : m ⟶ n)
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (f : (fiberAbelianLowerShriek F J m).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj A) ⟶ G) :
    fiberStageLowerShriekHomEquiv F J K u0 n A G
        (fiberLowerShriekInverseImage_map F J K u0 A φ ≫ f) =
      (IsAugmentation.abelianStagePushforward_adjunction F J K u0 n).homEquiv A _
        ((IsAugmentation.abelianStageInverseImage_comp F J K u0 φ).inv.app A ≫
          fiberAbelianLowerShriek_component F J φ
            ((IsAugmentation.abelianStageInverseImage F J K u0 m).obj A) ≫
          (fiberRestrict F J AddCommGrpCat.{w} n).map f) := by
  simp only [fiberStageLowerShriekHomEquiv,
    IsAugmentation.abelianStageLowerShriekAdjunction, Adjunction.comp_homEquiv,
    Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_right]
  simp only [fiberLowerShriekInverseImage_map, Equiv.apply_symm_apply, Category.assoc]

/-- Positive-degree exactness of the actual lower-shriek resolution, obtained
from its proved augmentation quasi-isomorphism. -/
theorem fiberInverseImageComplex_exactAt_succ
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w}) (n : ℕ) :
    (fiberInverseImageComplex F J K u0 A).ExactAt (n + 1) := by
  apply (exactAt_iff_of_quasiIsoAt
    (fiberInverseImageAugmentation F J K u0 A) (n + 1)).2
  apply HomologicalComplex.ExactAt.of_isZero
  exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

/-- Applying Hom into an injective sheaf to the actual resolution is exact
in positive degrees. This is an existence statement, with no chosen extension
added to the resolution data. -/
theorem fiberInverseImageComplex_hom_exact_of_injective
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) [Injective G]
    (n : ℕ) (f : (fiberInverseImageComplex F J K u0 A).X (n + 1) ⟶ G)
    (hf : (fiberInverseImageComplex F J K u0 A).d (n + 2) (n + 1) ≫ f = 0) :
    ∃ g : (fiberInverseImageComplex F J K u0 A).X n ⟶ G,
      (fiberInverseImageComplex F J K u0 A).d (n + 1) n ≫ g = f := by
  have h := (HomologicalComplex.exactAt_iff'
    (K := fiberInverseImageComplex F J K u0 A)
    (i := n + 2) (j := n + 1) (k := n) (by simp) (by simp)).1
      (fiberInverseImageComplex_exactAt_succ F J K u0 A n)
  exact ⟨h.descToInjective f hf, h.comp_descToInjective f hf⟩

/-- The Yoneda correspondence is contravariantly natural in the test sheaf. -/
theorem fiberStageLowerShriekHomEquiv_naturality_left (n : SimplexCategory)
    {A B : Sheaf K.toGrothendieck AddCommGrpCat.{w}} (f : A ⟶ B)
    {G : Sheaf (topology F J) AddCommGrpCat.{w}}
    (g : (fiberAbelianLowerShriek F J n).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj B) ⟶ G) :
    fiberStageLowerShriekHomEquiv F J K u0 n A G
      ((fiberAbelianLowerShriek F J n).map
        ((IsAugmentation.abelianStageInverseImage F J K u0 n).map f) ≫ g) =
      f ≫ fiberStageLowerShriekHomEquiv F J K u0 n B G g :=
  (IsAugmentation.abelianStageLowerShriekAdjunction F J K u0 n).homEquiv_naturality_left f g

/-- The same correspondence is covariantly natural in the total sheaf. -/
theorem fiberStageLowerShriekHomEquiv_naturality_right (n : SimplexCategory)
    (A : Sheaf K.toGrothendieck AddCommGrpCat.{w})
    {G H : Sheaf (topology F J) AddCommGrpCat.{w}}
    (g : (fiberAbelianLowerShriek F J n).obj
      ((IsAugmentation.abelianStageInverseImage F J K u0 n).obj A) ⟶ G) (f : G ⟶ H) :
    fiberStageLowerShriekHomEquiv F J K u0 n A H (g ≫ f) =
      fiberStageLowerShriekHomEquiv F J K u0 n A G g ≫
        (IsAugmentation.abelianStagePushforward F J K u0 n).map
          ((fiberRestrict F J AddCommGrpCat.{w} n).map f) :=
  (IsAugmentation.abelianStageLowerShriekAdjunction F J K u0 n).homEquiv_naturality_right g f

/-- Direct-image mate of `a_m ∘ f_φ = a_n` on abelian sheaves in the fiberwise case. -/
def IsAugmentation.abelianStagePushforward_comp {m n : SimplexCategory} (φ : m ⟶ n) :
    (F.map φ.op).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck ⋙
      IsAugmentation.abelianStagePushforward F J K u0 m ≅
    IsAugmentation.abelianStagePushforward F J K u0 n :=
  Functor.sheafPushforwardCocontinuousComp'
    ((J (op n)).toGrothendieck) ((J (op m)).toGrothendieck) K.toGrothendieck
    (F.map φ.op).toFunctor (IsAugmentation.stageFunctor F u0 m)
    (IsAugmentation.stageFunctor_compIso F J K u0 φ)

/-- Restriction along a total-category simplex arrow is natural within its target stage. -/
private theorem fiberRestrictMapPresheaf_naturality (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n)
    {V W : (F.obj (op n))ᵒᵖ} (η : V ⟶ W) :
    ((F.map φ.op).toFunctor.op ⋙
        ((fiberRestrict F J AddCommGrpCat.{w} m).obj G).obj).map η ≫
        G.obj.map (stageHom F φ W.unop).op =
      G.obj.map (stageHom F φ V.unop).op ≫
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G).obj.map η := by
  exact (whiskerRight (NatTrans.op (ιNatTrans φ.op)) G.obj).naturality η

/-- Presheaf-level transition `G_m ⟶ (f_φ)_* G_n`, the Ran mate of restriction along
`stageHom φ`. -/
def fiberRestrictMapPresheaf (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n) :
    ((fiberRestrict F J AddCommGrpCat.{w} m).obj G).obj ⟶
      (((F.map φ.op).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
          (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G)).obj :=
  ((F.map φ.op).toFunctor.op.ranAdjunction AddCommGrpCat.{w}).homEquiv
      ((fiberRestrict F J AddCommGrpCat.{w} m).obj G).obj
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G).obj
    { app := fun V ↦ G.obj.map (stageHom F φ V.unop).op
      naturality := fun _ _ η ↦ fiberRestrictMapPresheaf_naturality F J G φ η }

/-- Restriction of `G` along the total-category arrow `(φ, 𝟙) : V ⟶ u_φ(V)`. -/
def fiberRestrictMap (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (fiberRestrict F J AddCommGrpCat.{w} m).obj G ⟶
      ((F.map φ.op).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
        (J (op n)).toGrothendieck (J (op m)).toGrothendieck).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G) :=
  ObjectProperty.homMk (fiberRestrictMapPresheaf F J G φ)

set_option backward.isDefEq.respectTransparency false in
private theorem fiberRestrictMap_naturality
    {m n : SimplexCategory} (φ : m ⟶ n)
    {G H : Sheaf (topology F J) AddCommGrpCat.{w}} (α : G ⟶ H) :
    fiberRestrictMap F J G φ ≫
        ((F.map φ.op).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{w}
          (J (op n)).toGrothendieck (J (op m)).toGrothendieck).map
          ((fiberRestrict F J AddCommGrpCat.{w} n).map α) =
      (fiberRestrict F J AddCommGrpCat.{w} m).map α ≫ fiberRestrictMap F J H φ := by
  apply ObjectProperty.hom_ext
  change (fiberRestrictMapPresheaf F J G φ ≫
      (F.map φ.op).toFunctor.op.ran.map
        ((fiberRestrict F J AddCommGrpCat.{w} n).map α).hom) =
    (((fiberRestrict F J AddCommGrpCat.{w} m).map α).hom ≫
      fiberRestrictMapPresheaf F J H φ)
  dsimp only [fiberRestrictMapPresheaf]
  rw [← Adjunction.homEquiv_naturality_right]
  rw [← Adjunction.homEquiv_naturality_left]
  congr 1
  apply NatTrans.ext
  funext V
  exact α.hom.naturality (stageHom F φ V.unop).op

/-- The structure map `a_{m,*} G_m ⟶ a_{n,*} G_n` induced by a fiberwise simplex
operator `φ : m ⟶ n`. -/
def fiberAbelianStagePushforward_map (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (IsAugmentation.abelianStagePushforward F J K u0 m).obj
      ((fiberRestrict F J AddCommGrpCat.{w} m).obj G) ⟶
    (IsAugmentation.abelianStagePushforward F J K u0 n).obj
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G) :=
  (IsAugmentation.abelianStagePushforward F J K u0 m).map (fiberRestrictMap F J G φ) ≫
    (IsAugmentation.abelianStagePushforward_comp F J K u0 φ).hom.app
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G)

/-- The two maps `a_{0,*} G_0 ⇉ a_{1,*} G_1` induced by the coface operators `δ i`. -/
def fiberAbelianPushforwardParallel (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (i : Fin 2) :
    (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).obj
      ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).obj G) ⟶
    (IsAugmentation.abelianStagePushforward F J K u0 ⦋1⦌).obj
      ((fiberRestrict F J AddCommGrpCat.{w} ⦋1⦌).obj G) :=
  fiberAbelianStagePushforward_map F J K u0 G (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)

set_option backward.isDefEq.respectTransparency false in
private theorem fiberAbelianStagePushforward_map_naturality
    {m n : SimplexCategory} (φ : m ⟶ n)
    {G H : Sheaf (topology F J) AddCommGrpCat.{w}} (α : G ⟶ H) :
    (IsAugmentation.abelianStagePushforward F J K u0 m).map
        ((fiberRestrict F J AddCommGrpCat.{w} m).map α) ≫
      fiberAbelianStagePushforward_map F J K u0 H φ =
    fiberAbelianStagePushforward_map F J K u0 G φ ≫
      (IsAugmentation.abelianStagePushforward F J K u0 n).map
        ((fiberRestrict F J AddCommGrpCat.{w} n).map α) := by
  simp only [fiberAbelianStagePushforward_map, Category.assoc]
  rw [← Functor.map_comp_assoc]
  rw [← fiberRestrictMap_naturality]
  simp only [Functor.map_comp, Category.assoc]
  congr 1
  exact (IsAugmentation.abelianStagePushforward_comp F J K u0 φ).hom.naturality
    ((fiberRestrict F J AddCommGrpCat.{w} n).map α)


/-- A morphism of total sheaves carries equalizing sections to equalizing sections. -/
private theorem IsAugmentation.abelianPushforwardMap_condition
    {A B : Sheaf (topology F J) AddCommGrpCat.{w}} (α : A ⟶ B) :
    (equalizer.ι (fiberAbelianPushforwardParallel F J K u0 A 0)
        (fiberAbelianPushforwardParallel F J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).map
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).map α)) ≫
        fiberAbelianPushforwardParallel F J K u0 B 0 =
      (equalizer.ι (fiberAbelianPushforwardParallel F J K u0 A 0)
        (fiberAbelianPushforwardParallel F J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).map
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).map α)) ≫
        fiberAbelianPushforwardParallel F J K u0 B 1 := by
  change _ ≫
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).map
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).map α) ≫
      fiberAbelianStagePushforward_map F J K u0 B (SimplexCategory.δ 0) =
    _ ≫
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).map
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).map α) ≫
      fiberAbelianStagePushforward_map F J K u0 B (SimplexCategory.δ 1)
  rw [fiberAbelianStagePushforward_map_naturality F J K u0
    (SimplexCategory.δ 0) α]
  rw [fiberAbelianStagePushforward_map_naturality F J K u0
    (SimplexCategory.δ 1) α]
  simpa only [Category.assoc, fiberAbelianPushforwardParallel] using congrArg (fun t ↦
    t ≫ (IsAugmentation.abelianStagePushforward F J K u0 ⦋1⦌).map
      ((fiberRestrict F J AddCommGrpCat.{w} ⦋1⦌).map α))
    (equalizer.condition (fiberAbelianPushforwardParallel F J K u0 A 0)
      (fiberAbelianPushforwardParallel F J K u0 A 1))

/-- The equalizer morphism induced by a morphism of total sheaves. -/
private def IsAugmentation.abelianPushforwardMap
    {A B : Sheaf (topology F J) AddCommGrpCat.{w}} (α : A ⟶ B) :
    equalizer (fiberAbelianPushforwardParallel F J K u0 A 0)
      (fiberAbelianPushforwardParallel F J K u0 A 1) ⟶
      equalizer (fiberAbelianPushforwardParallel F J K u0 B 0)
        (fiberAbelianPushforwardParallel F J K u0 B 1) :=
  equalizer.lift (equalizer.ι (fiberAbelianPushforwardParallel F J K u0 A 0)
        (fiberAbelianPushforwardParallel F J K u0 A 1) ≫
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).map
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).map α))
    (IsAugmentation.abelianPushforwardMap_condition F J K u0 α)

/-- The induced equalizer morphisms preserve identities and composition. -/
private theorem IsAugmentation.abelianPushforwardMap_laws :
    (∀ A : Sheaf (topology F J) AddCommGrpCat.{w},
      IsAugmentation.abelianPushforwardMap F J K u0 (𝟙 A) =
        𝟙 (equalizer (fiberAbelianPushforwardParallel F J K u0 A 0)
          (fiberAbelianPushforwardParallel F J K u0 A 1))) ∧
    (∀ {A B E : Sheaf (topology F J) AddCommGrpCat.{w}} (α : A ⟶ B) (β : B ⟶ E),
      IsAugmentation.abelianPushforwardMap F J K u0 (α ≫ β) =
        IsAugmentation.abelianPushforwardMap F J K u0 α ≫
          IsAugmentation.abelianPushforwardMap F J K u0 β) := by
  constructor
  · intro A
    apply equalizer.hom_ext
    simp [IsAugmentation.abelianPushforwardMap, equalizer.lift_ι]
  · intro A B E α β
    apply equalizer.hom_ext
    simp [IsAugmentation.abelianPushforwardMap, Functor.map_comp, Category.assoc,
      equalizer.lift_ι, equalizer.lift_ι_assoc]

/-- Direct image `a_*` of abelian sheaves, sending `G` to the equalizer of
`a_{0,*} G_0 ⇉ a_{1,*} G_1`. -/
def IsAugmentation.abelianPushforward :
    Sheaf (topology F J) AddCommGrpCat.{w} ⥤
      Sheaf K.toGrothendieck AddCommGrpCat.{w} where
  obj G :=
    equalizer (fiberAbelianPushforwardParallel F J K u0 G 0)
      (fiberAbelianPushforwardParallel F J K u0 G 1)
  map α := IsAugmentation.abelianPushforwardMap F J K u0 α
  map_id A := (IsAugmentation.abelianPushforwardMap_laws F J K u0).1 A
  map_comp α β := (IsAugmentation.abelianPushforwardMap_laws F J K u0).2 α β

/-- The object `a_* G` is the equalizer of the two coface maps. -/
theorem IsAugmentation.abelianPushforward_obj
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (IsAugmentation.abelianPushforward F J K u0).obj G =
      equalizer (fiberAbelianPushforwardParallel F J K u0 G 0)
        (fiberAbelianPushforwardParallel F J K u0 G 1) := rfl

/-- The comparison `a_* G ⟶ a_{0,*} G_0`. -/
def IsAugmentation.abelianPushforwardι
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (IsAugmentation.abelianPushforward F J K u0).obj G ⟶
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋0⦌).obj
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋0⦌).obj G) :=
  equalizer.ι (fiberAbelianPushforwardParallel F J K u0 G 0)
    (fiberAbelianPushforwardParallel F J K u0 G 1)

/-- The presheaf transpose of a stage transition. All three factors are
canonical: the augmentation comparison, the test morphism, and restriction
along the total-category simplex arrow. -/
private def fiberStageTransitionTranspose
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n)
    (Q : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (f : (IsAugmentation.stageFunctor F u0 m).op ⋙ Q ⟶
      ((fiberRestrict F J AddCommGrpCat.{w} m).obj G).obj) :
    (IsAugmentation.stageFunctor F u0 n).op ⋙ Q ⟶
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G).obj :=
  whiskerRight (NatIso.op (IsAugmentation.stageFunctor_compIso F J K u0 φ)).hom Q ≫
    whiskerLeft (F.map φ.op).toFunctor.op f ≫
      { app := fun V ↦ G.obj.map (stageHom F φ V.unop).op
        naturality := fun _ _ η ↦ fiberRestrictMapPresheaf_naturality F J G φ η }

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed Čech transition agrees with transposition of restriction. -/
private theorem fiberAbelianStagePushforward_map_homEquiv
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {m n : SimplexCategory} (φ : m ⟶ n)
    (Q : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (f : (IsAugmentation.stageFunctor F u0 m).op ⋙ Q ⟶
      ((fiberRestrict F J AddCommGrpCat.{w} m).obj G).obj) :
    ((IsAugmentation.stageFunctor F u0 m).op.ranAdjunction AddCommGrpCat.{w}).homEquiv
        Q _ f ≫ (fiberAbelianStagePushforward_map F J K u0 G φ).hom =
      ((IsAugmentation.stageFunctor F u0 n).op.ranAdjunction AddCommGrpCat.{w}).homEquiv
        Q _ (fiberStageTransitionTranspose F J K u0 G φ Q f) := by
  change _ ≫ ((IsAugmentation.stageFunctor F u0 m).op.ran.map
    (fiberRestrictMapPresheaf F J G φ) ≫ _) = _
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right]
  dsimp only [fiberRestrictMapPresheaf]
  rw [← Adjunction.homEquiv_naturality_left]
  dsimp only [IsAugmentation.abelianStagePushforward_comp]
  erw [Functor.sheafPushforwardCocontinuousComp'_homEquiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fiberStageTransitionTranspose_id
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : SimplexCategory)
    (Q : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (f : (IsAugmentation.stageFunctor F u0 n).op ⋙ Q ⟶
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G).obj) :
    fiberStageTransitionTranspose F J K u0 G (𝟙 n) Q f = f := by
  apply NatTrans.ext
  funext V
  have h : (F.map (𝟙 n).op).toFunctor.op.obj V = V := by
    change op ((F.map (𝟙 (op n))).toFunctor.obj V.unop) = V
    rw [F.map_id]
    rfl
  have hs : stageHom F (𝟙 n) V.unop ≫
      (ι F (op n)).map (eqToHom (congrArg Opposite.unop h)) =
        𝟙 ((ι F (op n)).obj V.unop) := by
    apply Grothendieck.ext _ _ (by simp [stageHom, ι])
    simp [stageHom, ι, eqToHom_map]
  change Q.map ((IsAugmentation.stageFunctor_compIso F J K u0 (𝟙 n)).hom.app V.unop).op ≫
    f.app ((F.map (𝟙 n).op).toFunctor.op.obj V) ≫
      G.obj.map (stageHom F (𝟙 n) V.unop).op = f.app V
  erw [f.congr h]
  simp only [Functor.comp_map, Category.assoc]
  change _ ≫ _ ≫ f.app V ≫
    G.obj.map ((ι F (op n)).map (eqToHom h.symm).unop).op ≫
      G.obj.map (stageHom F (𝟙 n) V.unop).op = _
  simp only [eqToHom_unop]
  rw [← G.obj.map_comp]
  change _ ≫ _ ≫ f.app V ≫ G.obj.map ((stageHom F (𝟙 n) V.unop ≫
    (ι F (op n)).map (eqToHom (congrArg Opposite.unop h))).op) = _
  rw [hs]
  simp [IsAugmentation.stageFunctor_compIso_eqToIso, eqToHom_map, Category.assoc]
  erw [G.obj.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem fiberStageTransitionTranspose_comp
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    {l m n : SimplexCategory} (φ : l ⟶ m) (ψ : m ⟶ n)
    (Q : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (f : (IsAugmentation.stageFunctor F u0 l).op ⋙ Q ⟶
      ((fiberRestrict F J AddCommGrpCat.{w} l).obj G).obj) :
    fiberStageTransitionTranspose F J K u0 G (φ ≫ ψ) Q f =
      fiberStageTransitionTranspose F J K u0 G ψ Q
        (fiberStageTransitionTranspose F J K u0 G φ Q f) := by
  apply NatTrans.ext
  funext V
  have h : (F.map (φ ≫ ψ).op).toFunctor.op.obj V =
      (F.map φ.op).toFunctor.op.obj ((F.map ψ.op).toFunctor.op.obj V) := by
    change op ((F.map (ψ.op ≫ φ.op)).toFunctor.obj V.unop) = _
    rw [F.map_comp]
    rfl
  have hs : stageHom F (φ ≫ ψ) V.unop ≫
      (ι F (op l)).map (eqToHom (congrArg Opposite.unop h)) =
      stageHom F ψ V.unop ≫
        stageHom F φ ((F.map ψ.op).toFunctor.obj V.unop) := by
    apply Grothendieck.ext _ _ (by simp [stageHom, ι])
    simp [stageHom, ι, eqToHom_map]
  change Q.map ((IsAugmentation.stageFunctor_compIso F J K u0 (φ ≫ ψ)).hom.app V.unop).op ≫
      f.app ((F.map (φ ≫ ψ).op).toFunctor.op.obj V) ≫
        G.obj.map (stageHom F (φ ≫ ψ) V.unop).op =
    Q.map ((IsAugmentation.stageFunctor_compIso F J K u0 ψ).hom.app V.unop).op ≫
      (Q.map ((IsAugmentation.stageFunctor_compIso F J K u0 φ).hom.app
        ((F.map ψ.op).toFunctor.obj V.unop)).op ≫
      f.app ((F.map φ.op).toFunctor.op.obj ((F.map ψ.op).toFunctor.op.obj V)) ≫
        G.obj.map (stageHom F φ ((F.map ψ.op).toFunctor.obj V.unop)).op) ≫
      G.obj.map (stageHom F ψ V.unop).op
  erw [f.congr h]
  simp only [Functor.comp_map, Category.assoc]
  change _ ≫ _ ≫
    f.app ((F.map φ.op).toFunctor.op.obj ((F.map ψ.op).toFunctor.op.obj V)) ≫
      G.obj.map ((ι F (op l)).map (eqToHom h.symm).unop).op ≫
        G.obj.map (stageHom F (φ ≫ ψ) V.unop).op = _
  simp only [eqToHom_unop]
  rw [← G.obj.map_comp]
  change _ ≫ _ ≫
    f.app ((F.map φ.op).toFunctor.op.obj ((F.map ψ.op).toFunctor.op.obj V)) ≫
      G.obj.map ((stageHom F (φ ≫ ψ) V.unop ≫
        (ι F (op l)).map (eqToHom (congrArg Opposite.unop h))).op) = _
  rw [hs]
  simp [IsAugmentation.stageFunctor_compIso_eqToIso, eqToHom_map, Category.assoc,
    Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The simplex transition maps preserve identities and composition. -/
private theorem fiberPushforwardCosimplicial_laws (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (∀ n : SimplexCategory,
      fiberAbelianStagePushforward_map F J K u0 G (𝟙 n) =
        𝟙 ((IsAugmentation.abelianStagePushforward F J K u0 n).obj
          ((fiberRestrict F J AddCommGrpCat.{w} n).obj G))) ∧
    (∀ {l m n : SimplexCategory} (φ : l ⟶ m) (ψ : m ⟶ n),
      fiberAbelianStagePushforward_map F J K u0 G (φ ≫ ψ) =
        fiberAbelianStagePushforward_map F J K u0 G φ ≫
          fiberAbelianStagePushforward_map F J K u0 G ψ) := by
  constructor
  · intro n
    apply ObjectProperty.hom_ext
    apply Adjunction.homEquiv_hom_ext
      ((IsAugmentation.stageFunctor F u0 n).op.ranAdjunction AddCommGrpCat.{w})
    intro Q f
    change _ ≫ (fiberAbelianStagePushforward_map F J K u0 G (𝟙 n)).hom =
      ((IsAugmentation.stageFunctor F u0 n).op.ranAdjunction AddCommGrpCat.{w}).homEquiv
        Q _ f ≫ 𝟙 _
    rw [Category.comp_id]
    exact (fiberAbelianStagePushforward_map_homEquiv F J K u0 G (𝟙 n) Q f).trans
      (congrArg _ (fiberStageTransitionTranspose_id F J K u0 G n Q f))
  · intro l m n φ ψ
    apply ObjectProperty.hom_ext
    apply Adjunction.homEquiv_hom_ext
      ((IsAugmentation.stageFunctor F u0 l).op.ranAdjunction AddCommGrpCat.{w})
    intro Q f
    change _ = (_ ≫ (fiberAbelianStagePushforward_map F J K u0 G φ).hom) ≫
      (fiberAbelianStagePushforward_map F J K u0 G ψ).hom
    exact (fiberAbelianStagePushforward_map_homEquiv F J K u0 G (φ ≫ ψ) Q f).trans
      ((congrArg _ (fiberStageTransitionTranspose_comp F J K u0 G φ ψ Q f)).trans
        ((fiberAbelianStagePushforward_map_homEquiv F J K u0 G ψ Q
          (fiberStageTransitionTranspose F J K u0 G φ Q f)).symm.trans
            (congrArg (fun t ↦ t ≫ (fiberAbelianStagePushforward_map F J K u0 G ψ).hom)
              (fiberAbelianStagePushforward_map_homEquiv F J K u0 G φ Q f).symm)))

/-- The cosimplicial abelian sheaf `n ↦ a_{n,*} G_n` on `D`. -/
def fiberPushforwardCosimplicial (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CosimplicialObject (Sheaf K.toGrothendieck AddCommGrpCat.{w}) where
  obj n :=
    (IsAugmentation.abelianStagePushforward F J K u0 n).obj
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj G)
  map φ := fiberAbelianStagePushforward_map F J K u0 G φ
  map_id n := (fiberPushforwardCosimplicial_laws F J K u0 G).1 n
  map_comp φ ψ := (fiberPushforwardCosimplicial_laws F J K u0 G).2 φ ψ

/-- Degree `n` of `fiberPushforwardCosimplicial` is the abelian sheaf `a_{n,*} G_n`. -/
theorem fiberPushforwardCosimplicial_obj (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : SimplexCategory) :
    (fiberPushforwardCosimplicial F J K u0 G).obj n =
      (IsAugmentation.abelianStagePushforward F J K u0 n).obj
        ((fiberRestrict F J AddCommGrpCat.{w} n).obj G) := rfl

/-- The unaugmented cochain `a_{0,*} G_0 → a_{1,*} G_1 → ⋯` of abelian sheaves on
`D`. -/
abbrev fiberCechComplex (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex (Sheaf K.toGrothendieck AddCommGrpCat.{w}) ℕ :=
  (alternatingCofaceMapComplex _).obj (fiberPushforwardCosimplicial F J K u0 G)

/-- Degree `n` of `fiberCechComplex` is `a_{n,*} G_n`. -/
theorem fiberCechComplex_X (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : ℕ) :
    (fiberCechComplex F J K u0 G).X n =
      (fiberPushforwardCosimplicial F J K u0 G).obj ⦋n⦌ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Differentials of `fiberCechComplex` are the alternating sums of coface maps. -/
theorem fiberCechComplex_d_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : ℕ) :
    (fiberCechComplex F J K u0 G).d n (n + 1) =
      ∑ i : Fin (n + 2),
        (-1 : ℤ) ^ (i : ℕ) • (fiberPushforwardCosimplicial F J K u0 G).δ i := by
  simp [fiberCechComplex, alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
    AlternatingCofaceMapComplex.objD]

/-- The connecting differential `a_* G ⟶ a_{0,*} G_0` from `single₀ (a_* G)` into
the unaugmented cochain. -/
def fiberCechConnect_d₀ (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj
        ((IsAugmentation.abelianPushforward F J K u0).obj G)).X 0 ⟶
      (fiberCechComplex F J K u0 G).X 0 :=
  IsAugmentation.abelianPushforwardι F J K u0 G

/-- The connecting differential is the equalizer comparison `a_* G ⟶ a_{0,*} G_0`. -/
theorem fiberCechConnect_d₀_eq (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberCechConnect_d₀ F J K u0 G = IsAugmentation.abelianPushforwardι F J K u0 G := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The connecting differential annihilates the outgoing differential of
`single₀ (a_* G)`. -/
theorem fiberCechConnect_comp_d₀ (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    ((ChainComplex.single₀ _).obj
          ((IsAugmentation.abelianPushforward F J K u0).obj G)).d 1 0 ≫
        fiberCechConnect_d₀ F J K u0 G = 0 := by
  change (0 : _ ⟶ _) ≫ _ = 0
  simp only [zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The connecting differential equalizes the first coface of the unaugmented
cochain. -/
theorem fiberCechConnect_d₀_comp (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    fiberCechConnect_d₀ F J K u0 G ≫ (fiberCechComplex F J K u0 G).d 0 1 = 0 := by
  rw [fiberCechComplex_d_eq]
  change equalizer.ι (fiberAbelianPushforwardParallel F J K u0 G 0)
    (fiberAbelianPushforwardParallel F J K u0 G 1) ≫
    (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      fiberAbelianStagePushforward_map F J K u0 G (SimplexCategory.δ i)) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
  change equalizer.ι (fiberAbelianPushforwardParallel F J K u0 G 0)
    (fiberAbelianPushforwardParallel F J K u0 G 1) ≫
    ((1 : ℤ) • fiberAbelianPushforwardParallel F J K u0 G 0 +
      (-1 : ℤ) • fiberAbelianPushforwardParallel F J K u0 G 1) = 0
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, Preadditive.comp_sub,
    sub_eq_zero]
  exact equalizer.condition _ _

/-- Connecting data for the ℤ-indexed cochain, with `a_* G` in degree `-1`. -/
def fiberCechConnect (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex.ConnectData
      ((ChainComplex.single₀ _).obj ((IsAugmentation.abelianPushforward F J K u0).obj G))
      (fiberCechComplex F J K u0 G) where
  d₀ := fiberCechConnect_d₀ F J K u0 G
  comp_d₀ := fiberCechConnect_comp_d₀ F J K u0 G
  d₀_comp := fiberCechConnect_d₀_comp F J K u0 G

/-- The canonical cochain `0 → a_* G → a_{0,*} G_0 → a_{1,*} G_1 → ⋯` of abelian
sheaves on `D`. -/
def fiberAugmentationCechCochain (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    CochainComplex (Sheaf K.toGrothendieck AddCommGrpCat.{w}) ℤ :=
  (fiberCechConnect F J K u0 G).cochainComplex

/-- Degree `-1` of `fiberAugmentationCechCochain` is the abelian sheaf `a_* G`. -/
theorem fiberAugmentationCechCochain_X_negOne
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberAugmentationCechCochain F J K u0 G).X (-1) =
      (IsAugmentation.abelianPushforward F J K u0).obj G := rfl

/-- Degree `n ≥ 0` of `fiberAugmentationCechCochain` is `a_{n,*} G_n`. -/
theorem fiberAugmentationCechCochain_X_ofNat
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) (n : ℕ) :
    (fiberAugmentationCechCochain F J K u0 G).X n =
      (IsAugmentation.abelianStagePushforward F J K u0 ⦋n⦌).obj
        ((fiberRestrict F J AddCommGrpCat.{w} ⦋n⦌).obj G) := rfl

/-- The differential out of degree `-1` is the comparison `a_* G ⟶ a_{0,*} G_0`. -/
theorem fiberAugmentationCechCochain_d_negOne_zero
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) :
    (fiberAugmentationCechCochain F J K u0 G).d (-1) 0 =
      fiberCechConnect_d₀ F J K u0 G := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmented Čech cochain is exact in degrees `-1` and `0`. -/
theorem fiberAugmentationCechCochain_exactAt_negOne_zero
    (G : Sheaf (topology F J) AddCommGrpCat.{w})
    (n : ℤ) (hn : n = (-1 : ℤ) ∨ n = (0 : ℤ)) :
    (fiberAugmentationCechCochain F J K u0 G).ExactAt n := by
  rcases hn with rfl | rfl
  · apply (HomologicalComplex.exactAt_iff' (K := fiberAugmentationCechCochain F J K u0 G)
      (i := (-2 : ℤ)) (j := (-1 : ℤ)) (k := 0)
      (by simp) (by simp)).2
    apply (ShortComplex.exact_iff_mono _ ?_).2
    · change Mono (equalizer.ι (fiberAbelianPushforwardParallel F J K u0 G 0)
        (fiberAbelianPushforwardParallel F J K u0 G 1))
      infer_instance
    · change ((ChainComplex.single₀ _).obj
        ((IsAugmentation.abelianPushforward F J K u0).obj G)).d 1 0 = 0
      rfl
  · apply (HomologicalComplex.exactAt_iff' (K := fiberAugmentationCechCochain F J K u0 G)
      (i := (-1 : ℤ)) (j := (0 : ℤ)) (k := 1)
      (by simp) (by simp)).2
    have hd : (fiberCechComplex F J K u0 G).d 0 1 =
        fiberAbelianPushforwardParallel F J K u0 G 0 -
          fiberAbelianPushforwardParallel F J K u0 G 1 := by
      rw [fiberCechComplex_d_eq]
      change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
        fiberAbelianStagePushforward_map F J K u0 G (SimplexCategory.δ i)) = _
      simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      change (1 : ℤ) • fiberAbelianPushforwardParallel F J K u0 G 0 +
        (-1 : ℤ) • fiberAbelianPushforwardParallel F J K u0 G 1 = _
      simp [sub_eq_add_neg]
    change (ShortComplex.mk
      (equalizer.ι (fiberAbelianPushforwardParallel F J K u0 G 0)
        (fiberAbelianPushforwardParallel F J K u0 G 1))
      ((fiberCechComplex F J K u0 G).d 0 1) _).Exact
    apply ShortComplex.exact_of_f_is_kernel
    apply KernelFork.IsLimit.ofι'
    intro A k hk
    have heq : k ≫ fiberAbelianPushforwardParallel F J K u0 G 0 =
        k ≫ fiberAbelianPushforwardParallel F J K u0 G 1 := by
      change k ≫ (fiberCechComplex F J K u0 G).d 0 1 = 0 at hk
      simpa only [hd, Preadditive.comp_sub, sub_eq_zero] using hk
    exact ⟨equalizer.lift k heq, by simp⟩

/-- The augmented Čech cochain of an injective total sheaf is acyclic. -/
theorem fiberAugmentationCechCochain_acyclic_of_injective
    (G : Sheaf (topology F J) AddCommGrpCat.{w}) [Injective G] :
    (fiberAugmentationCechCochain F J K u0 G).Acyclic := sorry

end CategoryTheory.Grothendieck
