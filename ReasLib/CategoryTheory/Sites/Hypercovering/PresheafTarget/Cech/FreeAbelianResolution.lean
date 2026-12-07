module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The actual free abelian sheaf complex of a presheaf-target hypercover

The complex and augmentation below use the given simplicial presheaf and its given
augmentation. They require only weak sheafification. No exactness assertion is part of
these data. Local-hypercover acyclicity is a separate assertion; exactness in a given
degree suffices for the injective Hom argument proved here.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech.FreeAbelianResolution

open AlgebraicTopology Limits Opposite
open scoped Simplicial

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

-- In a category with zero morphisms a terminal object is also a zero object.
-- This uses limits of sheaves, which do not require left exact sheafification.
local instance : HasZeroObject (Sheaf J AddCommGrpCat.{max w v}) :=
  hasZeroObject_of_hasTerminal_object

/-- Degreewise free abelian sheafification of the actual hypercovering presheaf. -/
abbrev simplicial (K : HypercoveringOf J G) :
    SimplicialObject (Sheaf J AddCommGrpCat.{max w v}) :=
  hypercoveringPresheaf K.simplicial ⋙ J.freeAbelianSheafFunctor

/-- The given augmentation, freely abelianized and sheafified degreewise. -/
def augmented (K : HypercoveringOf J G) :
    SimplicialObject.Augmented (Sheaf J AddCommGrpCat.{max w v}) where
  left := simplicial K
  right := J.freeAbelianSheaf G
  hom := Functor.whiskerRight K.augmentation J.freeAbelianSheafFunctor ≫
    (Functor.constComp SimplexCategoryᵒᵖ G J.freeAbelianSheafFunctor).hom

/-- The alternating-face chain complex of the actual free abelian sheaves. -/
abbrev complex (K : HypercoveringOf J G) :
    ChainComplex (Sheaf J AddCommGrpCat.{max w v}) ℕ :=
  (alternatingFaceMapComplex _).obj (simplicial K)

/-- In degree `n`, the generators are precisely the sections of the given hypercover. -/
@[simp]
theorem complex_X (K : HypercoveringOf J G) (n : ℕ) :
    (complex K).X n =
      J.freeAbelianSheaf ((hypercoveringPresheaf K.simplicial).obj (op ⦋n⦌)) := rfl

/-- The differential is the alternating sum of the freely abelianized face maps. -/
theorem complex_d (K : HypercoveringOf J G) (n : ℕ) :
    (complex K).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        J.freeAbelianSheafFunctor.map ((hypercoveringPresheaf K.simplicial).δ i) := by
  rw [alternatingFaceMapComplex_obj_d]
  rfl

/-- The canonical chain augmentation to the free abelian sheaf on the target in degree zero. -/
def augmentation (K : HypercoveringOf J G) :
    complex K ⟶ (ChainComplex.single₀ _).obj (J.freeAbelianSheaf G) :=
  AlternatingFaceMapComplex.ε.app (augmented K)

/-- The degree-zero component is induced by the specified hypercover augmentation. -/
@[simp]
theorem augmentation_f_zero (K : HypercoveringOf J G) :
    (augmentation K).f 0 = J.freeAbelianSheafFunctor.map K.zeroMap := by
  simp [augmentation, augmented]
  rfl

/-- The chain augmentation vanishes in every positive degree. -/
@[simp]
theorem augmentation_f_succ (K : HypercoveringOf J G) (n : ℕ) :
    (augmentation K).f (n + 1) = 0 := rfl

/-! The generic local-hypercover theorem specializes directly to the actual
free-abelian-sheaf complex attached to a presheaf-target hypercovering. -/
theorem complex_exactAt_succ_of_isLocalHypercover (K : HypercoveringOf J G) (n : ℕ) :
    (complex K).ExactAt (n + 1) := by
  exact SimplicialObject.Augmented.IsLocalHypercover.Homology.exactAt_of_isLocalHypercover
    J (augmentedPresheaf_isLocalHypercover K) (p := n + 1) (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- The Čech-to-Hom comparison for this chain complex is the identity on each group
of morphisms. Compatibility with differentials is additivity of precomposition. -/
def homComplexIso (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    Cech.complex K I ≅
      ((preadditiveYoneda.obj I).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (complex K).op :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
    rintro i j (rfl : i + 1 = j)
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    simp only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.op_d,
      AlgebraicTopology.alternatingFaceMapComplex_obj_d]
    change _ = (AlternatingCofaceMapComplex.obj
      ((hypercoveringPresheaf K.simplicial).rightOp ⋙ Cech.sectionsFunctor I)).d i (i + 1)
    dsimp only [AlternatingCofaceMapComplex.obj]
    rw [CochainComplex.of_d]
    change (preadditiveYoneda.obj I).map
        (∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
          J.freeAbelianSheafFunctor.map
            ((hypercoveringPresheaf K.simplicial).δ k)).op =
      ∑ k : Fin (i + 2), (-1 : ℤ) ^ (k : ℕ) •
        (preadditiveYoneda.obj I).map
          (J.freeAbelianSheafFunctor.map
            ((hypercoveringPresheaf K.simplicial).δ k)).op
    simp only [op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul])

/-- The comparison acts identically on morphisms in every degree. -/
@[simp]
theorem homComplexIso_hom_f (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) (n : ℕ) :
    (homComplexIso K I).hom.f n = 𝟙 _ := rfl

/-- Contravariant Hom into an injective object preserves an exact short complex.
This argument only uses the cokernel and its monomorphism supplied by exactness;
it does not require the source category to be abelian. -/
theorem exact_hom_of_injective
    {D : Type*} [Category* D] [Preadditive D]
    (S : ShortComplex D) (hS : S.Exact) (I : D) [Injective I] :
    (S.op.map (preadditiveYoneda.obj I)).Exact := by
  letI : S.HasHomology := hS.hasHomology
  let h := S.rightHomologyData
  letI : Mono h.g' := hS.mono_g' h
  rw [ShortComplex.ab_exact_iff]
  intro f hf
  change S.f ≫ f = 0 at hf
  obtain ⟨g, hg⟩ := Injective.factors (h.descQ f hf) h.g'
  refine ⟨g, ?_⟩
  change S.g ≫ g = f
  rw [← h.p_g', Category.assoc, hg, h.p_descQ]

/-- Exactness of the actual free abelian sheaf complex implies vanishing of Čech
cohomology with injective coefficients, using only weak sheafification. -/
theorem cohomology_isZero_of_exactAt (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) [Injective I] (p : ℕ)
    (h : (complex K).ExactAt p) :
    IsZero (Cech.cohomology K I p) := by
  have hHom :
      (((preadditiveYoneda.obj I).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (HomologicalComplex.op (complex K))).ExactAt p := by
    change (((complex K).sc p).op.map (preadditiveYoneda.obj I)).Exact
    exact exact_hom_of_injective _ h I
  exact (hHom.of_iso (homComplexIso K I).symm).isZero_homology

end CategoryTheory.HypercoveringOf.Cech.FreeAbelianResolution
