module

public import ReasLib.AlgebraicTopology.SimplicialObject.CostandardSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Limits.Shapes.Products.Reindex
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Costandard powers and coskeleton projections

The costandard `k`-simplex indexes a simplicial power of an object `T`.  In degree `n + 1`,
the unit into the `n`-coskeleton forgets exactly the factors indexed by surjective maps
`[k] ⟶ [n + 1]`.  The target is therefore naturally the power indexed by nonsurjective maps,
and the unit is the corresponding product projection.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.CostandardPower

variable {C : Type u} [Category.{v} C]

/-- The maps indexing degree `q` of the power represented by the costandard `k`-simplex. -/
@[stacks 01GJ "costandard simplex-map indices"]
abbrev Index (k q : ℕ) := ⦋k⦌ ⟶ ⦋q⦌

/-- The boundary indices: simplex maps whose image omits at least one vertex. -/
@[stacks 01GJ "nonsurjective costandard indices"]
abbrev BoundaryIndex (k q : ℕ) :=
  {alpha : Index k q // ¬Function.Surjective alpha.toOrderHom}

/-- A costandard index is nonsurjective exactly when the corresponding simplex of the
standard simplex lies in its boundary. -/
@[stacks 01GJ "costandard boundary-index criterion"]
theorem mem_boundary_iff (alpha : Index k q) :
    SSet.stdSimplex.objEquiv.{w}.symm alpha ∈
        (SSet.boundary.{w} q).obj (op ⦋k⦌) ↔
      ¬Function.Surjective alpha.toOrderHom := by
  change ¬Function.Surjective (SSet.stdSimplex.asOrderHom
    (SSet.stdSimplex.objEquiv.symm alpha)) ↔ _
  rfl

/-- Nonsurjective costandard indices are canonically the simplices of the standard-simplex
boundary in the corresponding degree. -/
@[stacks 01GJ "costandard indices as boundary simplices"]
noncomputable def boundaryEquiv (k q : ℕ) :
    BoundaryIndex k q ≃ (SSet.boundary.{w} q).obj (op ⦋k⦌) :=
  SSet.stdSimplex.objEquiv.{w}.symm.subtypeEquiv
    (fun alpha ↦ (mem_boundary_iff.{w} alpha).symm)

/-- The boundary equivalence retains the underlying simplex map. -/
@[simp, stacks 01GJ "costandard boundary equivalence application"]
theorem boundaryEquiv_apply (alpha : BoundaryIndex k q) :
    SSet.stdSimplex.objEquiv.{w} (boundaryEquiv.{w} k q alpha).1 = alpha.1 := by
  exact SSet.stdSimplex.objEquiv.{w}.apply_symm_apply alpha.1

/-- The canonical inclusion of boundary indices into all costandard indices. -/
@[stacks 01GJ "boundary-index inclusion"]
def boundaryInclusion (k q : ℕ) : BoundaryIndex k q ↪ Index k q :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The costandard simplex maps whose canonical image has dimension at most `n`. -/
@[stacks 01GJ "bounded-rank costandard indices"]
abbrev RankIndex (k n : ℕ) (q : SimplexCategory) :=
  { alpha : ⦋k⦌ ⟶ q // (image alpha).len ≤ n }

namespace RankIndex

/-- Postcomposition preserves the dimension bound on the canonical image. -/
@[stacks 01GJ "bounded-rank indices under postcomposition"]
theorem map_mem {k n : ℕ} {q r : SimplexCategory} (f : q ⟶ r)
    (alpha : RankIndex k n q) :
    (image (alpha.1 ≫ f)).len ≤ n := by
  calc
    (image (alpha.1 ≫ f)).len ≤ (image (image.ι alpha.1 ≫ f)).len := by
      simpa only [image.fac_assoc] using
        SimplexCategory.len_le_of_mono
          (image.preComp (factorThruImage alpha.1) (image.ι alpha.1 ≫ f))
    _ ≤ (image alpha.1).len :=
      SimplexCategory.len_le_of_epi (factorThruImage (image.ι alpha.1 ≫ f))
    _ ≤ n := alpha.2

/-- Postcompose a bounded-rank costandard index. -/
@[stacks 01GJ "postcomposition of bounded-rank indices"]
def map {k n : ℕ} {q r : SimplexCategory} (f : q ⟶ r) :
    RankIndex k n q → RankIndex k n r :=
  fun alpha ↦ ⟨alpha.1 ≫ f, map_mem f alpha⟩

/-- Postcomposition does not change the underlying simplex-map formula. -/
@[simp, stacks 01GJ "bounded-rank postcomposition formula"]
theorem map_val {k n : ℕ} {q r : SimplexCategory} (f : q ⟶ r)
    (alpha : RankIndex k n q) :
    (map f alpha).1 = alpha.1 ≫ f := rfl

/-- Bounded-rank postcomposition by an identity is the identity. -/
@[stacks 01GJ "bounded-rank identity postcomposition"]
theorem map_id (k n : ℕ) (q : SimplexCategory) :
    TypeCat.ofHom (map (k := k) (n := n) (𝟙 q)) =
      𝟙 (RankIndex k n q) := by
  apply ConcreteCategory.hom_ext
  intro alpha
  apply Subtype.ext
  exact Category.comp_id alpha.1

/-- Bounded-rank postcomposition respects composition. -/
@[stacks 01GJ "bounded-rank composition postcomposition"]
theorem map_comp {k n : ℕ} {q r s : SimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    TypeCat.ofHom (map (k := k) (n := n) (f ≫ g)) =
      TypeCat.ofHom (map f) ≫ TypeCat.ofHom (map g) := by
  apply ConcreteCategory.hom_ext
  intro alpha
  apply Subtype.ext
  exact (Category.assoc alpha.1 f g).symm

/-- Every index into an `n`-truncated simplex has image dimension at most `n`. -/
@[stacks 01GJ "bounded-rank indices in truncated degrees"]
theorem low_mem {k n : ℕ} (q : SimplexCategory.Truncated n)
    (alpha : ⦋k⦌ ⟶ q.obj) :
    (image alpha).len ≤ n := by
  exact (SimplexCategory.len_le_of_mono (image.ι alpha)).trans q.property

/-- Regard any costandard index into an `n`-truncated simplex as bounded-rank. -/
@[stacks 01GJ "costandard indices as bounded-rank indices"]
def low {k n : ℕ} (q : SimplexCategory.Truncated n) :
    (⦋k⦌ ⟶ q.obj) → RankIndex k n q.obj :=
  fun alpha ↦ ⟨alpha, low_mem q alpha⟩

/-- The canonical image of a bounded-rank index, bundled in the truncated simplex category. -/
@[stacks 01GJ "image simplex of a bounded-rank index"]
def imageObject {k n : ℕ} {q : SimplexCategory} (alpha : RankIndex k n q) :
    SimplexCategory.Truncated n :=
  ⟨image alpha.1, alpha.2⟩

end RankIndex

/-- Bounded-rank costandard indices form a covariant functor of the target simplex. -/
@[stacks 01GJ "bounded-rank costandard index functor"]
def rankIndexFunctor (k n : ℕ) : SimplexCategory ⥤ Type where
  obj q := RankIndex k n q
  map f := TypeCat.ofHom (RankIndex.map f)
  map_id q := RankIndex.map_id k n q
  map_comp f g := RankIndex.map_comp f g

/-- Every value of the bounded-rank costandard index functor is finite. -/
@[stacks 01GJ "finiteness of bounded-rank costandard indices"]
instance rankIndexFunctor.objFinite (k n : ℕ) :
    (rankIndexFunctor k n).ObjFinite := by
  constructor
  intro q
  change Finite (RankIndex k n q)
  infer_instance

/-- The simplicial object whose degree `q` is the product of copies of `T` indexed by maps
`[k] ⟶ [q]`. -/
@[stacks 01GJ "costandard simplicial power"]
abbrev object [HasFiniteProducts C] (k : ℕ) (T : C) : SimplicialObject C :=
  Functor.indexedProd (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).obj T)

/-- Costandard simplicial power as a functor of the repeated object. -/
@[stacks 01GJ "costandard simplicial power functor"]
abbrev functor [HasFiniteProducts C] (k : ℕ) : C ⥤ SimplicialObject C :=
  Functor.const SimplexCategoryᵒᵖ ⋙
    Functor.indexedProd.functor (C := C) (coyoneda.obj (op ⦋k⦌))

/-- The simplicial power retaining exactly the costandard indices of image dimension at most
`n`. -/
@[stacks 01GJ "bounded-rank costandard simplicial power"]
abbrev rankObject [HasFiniteProducts C] (k n : ℕ) (T : C) : SimplicialObject C :=
  Functor.indexedProd (rankIndexFunctor k n)
    ((Functor.const SimplexCategoryᵒᵖ).obj T)

/-- The bounded-rank costandard power as a functor of the repeated object. -/
@[stacks 01GJ "bounded-rank costandard power functor"]
abbrev rankFunctor [HasFiniteProducts C] (k n : ℕ) : C ⥤ SimplicialObject C :=
  Functor.const SimplexCategoryᵒᵖ ⋙
    Functor.indexedProd.functor (C := C) (rankIndexFunctor k n)

/-- The degree-`n + 1` part of the `n`-coskeleton of the costandard simplicial power. -/
@[stacks 01GJ "costandard power matching functor"]
abbrev matchingFunctor (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] : C ⥤ C :=
  functor (C := C) k ⋙ SimplicialObject.cosk n ⋙
    (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋n + 1⦌)

/-- The degree-`n + 1` component of the coskeleton unit for a costandard simplicial power. -/
@[stacks 01GJ "costandard power coskeleton unit"]
abbrev unitComponent (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :=
  ((coskAdj n).unit.app (object k T)).app (op ⦋n + 1⦌)

/-- At the first omitted degree, bounded image dimension is equivalent to
nonsurjectivity. -/
@[stacks 01GJ "bounded-rank top-degree criterion"]
theorem rank_top_iff (k n : ℕ) (alpha : Index k (n + 1)) :
    (image alpha).len ≤ n ↔ ¬Function.Surjective alpha.toOrderHom := by
  constructor
  · intro h hs
    haveI : Epi alpha := SimplexCategory.epi_iff_surjective.mpr hs
    haveI : Epi (image.ι alpha) := epi_image_of_epi alpha
    have h' := SimplexCategory.len_le_of_epi (image.ι alpha)
    change n + 1 ≤ (image alpha).len at h'
    omega
  · intro hs
    have hle := SimplexCategory.len_le_of_mono (image.ι alpha)
    change (image alpha).len ≤ n + 1 at hle
    by_contra h
    have heq : (image alpha).len = (⦋n + 1⦌ : SimplexCategory).len := by
      change (image alpha).len = n + 1
      omega
    haveI : IsIso (image.ι alpha) :=
      (SimplexCategory.isIso_iff_of_mono (image.ι alpha)).mpr heq
    apply hs
    apply SimplexCategory.epi_iff_surjective.mp
    rw [← image.fac alpha]
    infer_instance

/-- The bounded-rank indices in degree `n + 1` are canonically the boundary indices. -/
@[stacks 01GJ "bounded-rank top indices as boundary indices"]
def rankTopEquiv (k n : ℕ) :
    RankIndex k n ⦋n + 1⦌ ≃ BoundaryIndex k (n + 1) :=
  (Equiv.refl (Index k (n + 1))).subtypeEquiv (rank_top_iff k n)

/-- The top-degree bounded-rank equivalence retains the underlying simplex map. -/
@[simp, stacks 01GJ "bounded-rank top equivalence application"]
theorem rankTopEquiv_apply (k n : ℕ) (alpha : RankIndex k n ⦋n + 1⦌) :
    (rankTopEquiv k n alpha).1 = alpha.1 := rfl

namespace RankTruncationComparison

/-- The component of the canonical comparison from the bounded-rank power to the original
power in an `n`-truncated degree. -/
@[stacks 01GJ "bounded-rank truncation comparison component"]
def app [HasFiniteProducts C] (k n : ℕ) (T : C)
    (q : (SimplexCategory.Truncated n)ᵒᵖ) :
    ((truncation n).obj (rankObject k n T)).obj q ⟶
      ((truncation n).obj (object k T)).obj q :=
  Pi.lift (fun alpha : ⦋k⦌ ⟶ q.unop.obj ↦
    Pi.π (fun _ : RankIndex k n q.unop.obj ↦ T)
      (RankIndex.low q.unop alpha))

/-- The truncated comparison followed by a full-power projection is the bounded-rank
projection with the same underlying simplex map. -/
@[reassoc, stacks 01GJ "bounded-rank truncation comparison projection"]
theorem app_π [HasFiniteProducts C]
    (k n : ℕ) (T : C) (q : (SimplexCategory.Truncated n)ᵒᵖ)
    (alpha : ⦋k⦌ ⟶ q.unop.obj) :
    app k n T q ≫
        Pi.π (fun _ : ⦋k⦌ ⟶ q.unop.obj ↦ T) alpha =
      Pi.π (fun _ : RankIndex k n q.unop.obj ↦ T)
        (RankIndex.low q.unop alpha) := by
  exact Pi.lift_π _ alpha

/-- The bounded-rank truncation comparison components are natural in the truncated simplex. -/
@[stacks 01GJ "bounded-rank truncation comparison naturality"]
theorem naturality [HasFiniteProducts C]
    (k n : ℕ) (T : C) {q r : (SimplexCategory.Truncated n)ᵒᵖ} (f : q ⟶ r) :
    ((truncation n).obj (rankObject k n T)).map f ≫
        app k n T r =
      app k n T q ≫
        ((truncation n).obj (object k T)).map f := by
  apply Pi.hom_ext
  intro alpha
  erw [Category.assoc, app_π]
  erw [(Functor.indexedProd.map.π (rankIndexFunctor k n)
    ((Functor.const SimplexCategoryᵒᵖ).obj T)
    ((SimplexCategory.Truncated.inclusion n).op.map f)
    (RankIndex.low r.unop alpha)).w]
  erw [Category.assoc]
  erw [(Functor.indexedProd.map.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).obj T)
    ((SimplexCategory.Truncated.inclusion n).op.map f) alpha).w]
  erw [← Category.assoc, app_π]
  congr 1

end RankTruncationComparison

/-- Restricting the bounded-rank power through degree `n` maps canonically to the restriction
of the full costandard power. -/
@[stacks 01GJ "bounded-rank truncation comparison"]
def rankTruncationComparison [HasFiniteProducts C] (k n : ℕ) (T : C) :
    (truncation n).obj (rankObject k n T) ⟶
      (truncation n).obj (object k T) where
  app := RankTruncationComparison.app k n T
  naturality := fun _ _ f ↦ RankTruncationComparison.naturality k n T f

/-- The right-Kan universal property maps the explicit bounded-rank power to the chosen
coskeleton of the full costandard power. -/
@[stacks 01GJ "bounded-rank power to the chosen coskeleton"]
noncomputable def rankComparison (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    rankObject k n T ⟶ (cosk n).obj (object k T) :=
  ((cosk n).obj (object k T)).liftOfIsRightKanExtension
    ((coskAdj n).counit.app ((truncation n).obj (object k T)))
    (rankObject k n T) (rankTruncationComparison k n T)

/-- The right-Kan comparison recovers the bounded-rank truncation comparison after the
coskeleton counit. -/
@[reassoc, stacks 01GJ "bounded-rank right-Kan comparison factorization"]
theorem rankComparison_fac (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    (q : SimplexCategory.Truncated n) :
    (rankComparison k n T).app (op q.obj) ≫
        ((coskAdj n).counit.app ((truncation n).obj (object k T))).app (op q) =
      (rankTruncationComparison k n T).app (op q) := by
  exact Functor.liftOfIsRightKanExtension_fac_app _ _ _ _ _

/-- The bounded-rank right-Kan comparison is natural in the repeated object. -/
theorem rankComparison_naturality (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] {T T' : C} (f : T ⟶ T') :
    (rankFunctor k n).map f ≫ rankComparison k n T' =
      rankComparison k n T ≫ (cosk n).map ((functor k).map f) := by
  apply ((cosk n).obj (object k T')).hom_ext_of_isRightKanExtension
    ((coskAdj n).counit.app ((truncation n).obj (object k T')))
  apply NatTrans.ext
  funext q
  have hc := NatTrans.congr_app
    ((coskAdj n).counit.naturality ((truncation n).map ((functor k).map f))) q
  change ((cosk n).map ((functor k).map f)).app (op q.unop.obj) ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T'))).app q =
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app q ≫
      ((functor k).map f).app (op q.unop.obj) at hc
  change (((rankFunctor k n).map f).app (op q.unop.obj) ≫
    (rankComparison k n T').app (op q.unop.obj)) ≫ _ =
    ((rankComparison k n T).app (op q.unop.obj) ≫
      ((cosk n).map ((functor k).map f)).app (op q.unop.obj)) ≫ _
  simp only [Category.assoc]
  erw [hc, rankComparison_fac k n T' q.unop,
    ← Category.assoc, rankComparison_fac k n T q.unop]
  apply Pi.hom_ext
  intro alpha
  erw [Category.assoc, RankTruncationComparison.app_π]
  erw [Functor.indexedProd.hom.π (rankIndexFunctor k n)
    ((Functor.const SimplexCategoryᵒᵖ).map f) (op q.unop.obj)
    (RankIndex.low q.unop alpha)]
  erw [Category.assoc, Functor.indexedProd.hom.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).map f) (op q.unop.obj) alpha]
  erw [← Category.assoc, RankTruncationComparison.app_π]
  rfl

namespace RankRetraction
/-- The canonical image-factorization coordinate in any degree. -/
def coordinate (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    {q : SimplexCategory} (a : RankIndex k n q) :
    ((cosk n).obj (object k T)).obj (op q) ⟶ T :=
  ((cosk n).obj (object k T)).map (image.ι a.1).op ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) ≫ Pi.π _ (factorThruImage a.1)

/-- Image-factorization coordinates commute with simplex maps. -/
theorem coordinate_map (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    {q r : SimplexCategory} (f : q ⟶ r) (a : RankIndex k n q) :
    ((cosk n).obj (object k T)).map f.op ≫ coordinate k n T a =
      coordinate k n T (RankIndex.map f a) := by
  let b := RankIndex.map f a
  let sq : Arrow.mk a.1 ⟶ Arrow.mk b.1 :=
    Arrow.homMk' (𝟙 _) f (Category.id_comp _)
  let h : image a.1 ⟶ image b.1 := image.map sq
  let g : a.imageObject ⟶ b.imageObject := ObjectProperty.homMk h
  have hi : h ≫ image.ι b.1 = image.ι a.1 ≫ f := image.map_ι sq
  have he : factorThruImage a.1 ≫ h = factorThruImage b.1 := by
    exact (image.factor_map sq).trans (Category.id_comp _)
  have hc := ((coskAdj n).counit.app ((truncation n).obj (object k T))).naturality g.op
  change ((cosk n).obj (object k T)).map h.op ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) =
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op b.imageObject) ≫ (object k T).map h.op at hc
  unfold coordinate
  erw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← hi, op_comp,
    Functor.map_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (((cosk n).obj (object k T)).map h.op), hc]
  erw [Category.assoc]
  erw [(Functor.indexedProd.map.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).obj T) h.op (factorThruImage a.1)).w]
  simp only [Functor.const_obj_map]
  erw [Category.comp_id]
  change ((cosk n).obj (object k T)).map (image.ι b.1).op ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op b.imageObject) ≫
        Pi.π (fun _ : ⦋k⦌ ⟶ image b.1 ↦ T) (factorThruImage a.1 ≫ h) = _
  erw [he] <;> rfl

/-- The map from a coskeleton to its bounded-rank coordinate product. -/
def app (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) (q : SimplexCategoryᵒᵖ) :
    ((cosk n).obj (object k T)).obj q ⟶ (rankObject k n T).obj q :=
  Pi.lift (fun a ↦ coordinate k n T a)

@[reassoc]
theorem app_π (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) (q : SimplexCategoryᵒᵖ)
    (a : RankIndex k n q.unop) :
    app k n T q ≫ Pi.π (fun _ : RankIndex k n q.unop ↦ T) a =
      coordinate k n T a := Pi.lift_π _ _

/-- The coordinate product map is natural in the simplex. -/
theorem naturality (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    ((cosk n).obj (object k T)).map f ≫ app k n T r =
      app k n T q ≫ (rankObject k n T).map f := by
  apply Pi.hom_ext
  intro a
  erw [Category.assoc, app_π, Category.assoc]
  erw [(Functor.indexedProd.map.π (rankIndexFunctor k n)
    ((Functor.const SimplexCategoryᵒᵖ).obj T) f a).w]
  simp only [Functor.const_obj_map]
  erw [Category.comp_id, app_π]
  exact coordinate_map k n T f.unop a

/-- In truncated degrees the coordinate product map recovers the coskeleton counit. -/
theorem app_fac (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) (q : SimplexCategory.Truncated n) :
    app k n T (op q.obj) ≫ (rankTruncationComparison k n T).app (op q) =
      ((coskAdj n).counit.app ((truncation n).obj (object k T))).app (op q) := by
  apply Pi.hom_ext
  intro alpha
  erw [Category.assoc, RankTruncationComparison.app_π, app_π]
  let a := RankIndex.low q alpha
  let g : a.imageObject ⟶ q := ObjectProperty.homMk (image.ι a.1)
  have hc := ((coskAdj n).counit.app ((truncation n).obj (object k T))).naturality g.op
  change ((cosk n).obj (object k T)).map (image.ι a.1).op ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) =
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app (op q) ≫
      (object k T).map (image.ι a.1).op at hc
  change ((cosk n).obj (object k T)).map (image.ι a.1).op ≫
    (((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) ≫ Pi.π _ (factorThruImage a.1)) = _
  erw [← Category.assoc, hc, Category.assoc]
  erw [(Functor.indexedProd.map.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).obj T) (image.ι a.1).op
    (factorThruImage a.1)).w]
  simp only [Functor.const_obj_map]
  erw [Category.comp_id]
  change ((coskAdj n).counit.app ((truncation n).obj (object k T))).app (op q) ≫
    Pi.π (fun _ : ⦋k⦌ ⟶ q.obj ↦ T) (factorThruImage a.1 ≫ image.ι a.1) = _
  erw [image.fac] <;> rfl

end RankRetraction

/-- The canonical image-factorization coordinates assemble to a simplicial map. -/
def rankRetraction (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    (cosk n).obj (object k T) ⟶ rankObject k n T where
  app := RankRetraction.app k n T
  naturality := fun _ _ f ↦ RankRetraction.naturality k n T f

/-- The coordinate map followed by the right-Kan comparison is the identity. -/
theorem rankRetraction_comparison (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    rankRetraction k n T ≫ rankComparison k n T = 𝟙 _ := by
  apply ((cosk n).obj (object k T)).hom_ext_of_isRightKanExtension
    ((coskAdj n).counit.app ((truncation n).obj (object k T)))
  apply NatTrans.ext
  funext q
  change (RankRetraction.app k n T (op q.unop.obj) ≫
    (rankComparison k n T).app (op q.unop.obj)) ≫ _ = 𝟙 _ ≫ _
  erw [Category.assoc, rankComparison_fac k n T q.unop, Category.id_comp,
    RankRetraction.app_fac k n T q.unop]

/-- The coordinate of the matching object indexed by a bounded-rank simplex map, obtained
from its canonical image factorization. -/
@[stacks 01GJ "matching coordinate from the canonical image factorization"]
def matchingProjection (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    (alpha : RankIndex k n ⦋n + 1⦌) :
    (matchingFunctor (C := C) k n).obj T ⟶ T :=
  ((cosk n).obj (object k T)).map (image.ι alpha.1).op ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op alpha.imageObject) ≫
    Pi.π
      (fun _ : (coyoneda.obj (op ⦋k⦌)).obj (image alpha.1) ↦ T)
      (factorThruImage alpha.1)

namespace MatchingHom

/-- The explicit forward comparison from the chosen matching object to the boundary-indexed
power. -/
@[stacks 01GJ "matching object to boundary power component"]
def app (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    (matchingFunctor (C := C) k n).obj T ⟶
      (Pi.diagonal (C := C) (BoundaryIndex k (n + 1))).obj T :=
  Pi.lift (fun alpha : BoundaryIndex k (n + 1) ↦
    matchingProjection k n T ((rankTopEquiv k n).symm alpha))

/-- The forward matching comparison followed by a boundary-power projection is the canonical
image-factorization coordinate. -/
@[reassoc, stacks 01GJ "matching comparison boundary coordinate"]
theorem app_π (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C)
    (alpha : BoundaryIndex k (n + 1)) :
    app k n T ≫
        Pi.π (fun _ : BoundaryIndex k (n + 1) ↦ T) alpha =
      matchingProjection k n T ((rankTopEquiv k n).symm alpha) := by
  exact Pi.lift_π _ alpha

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The forward matching comparison is natural in the repeated object. -/
@[stacks 01GJ "matching object to boundary power naturality"]
theorem naturality (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] {T T' : C} (f : T ⟶ T') :
    (matchingFunctor (C := C) k n).map f ≫ app k n T' =
      app k n T ≫
        (Pi.diagonal (C := C) (BoundaryIndex k (n + 1))).map f := by
  apply Pi.hom_ext
  intro alpha
  erw [Category.assoc, app_π, Category.assoc, Pi.diagonal.π_naturality]
  erw [← Category.assoc (app k n T), app_π]
  let a := (rankTopEquiv k n).symm alpha
  let γ := (functor (C := C) k).map f
  let δ := (cosk n).map γ
  have hnat := δ.naturality (image.ι a.1).op
  have hc := NatTrans.congr_app
    ((coskAdj n).counit.naturality ((truncation n).map γ)) (op a.imageObject)
  change δ.app (op (image a.1)) ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T'))).app
      (op a.imageObject) =
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) ≫ γ.app (op (image a.1)) at hc
  change δ.app (op ⦋n + 1⦌) ≫
    (((cosk n).obj (object k T')).map (image.ι a.1).op ≫ _ ≫ _) =
    (((cosk n).obj (object k T)).map (image.ι a.1).op ≫ _ ≫ _) ≫ f
  erw [← Category.assoc, ← Category.assoc, ← hnat]
  simp only [Category.assoc]
  erw [← Category.assoc (δ.app (op (image a.1))), hc]
  simp only [Category.assoc]
  erw [Functor.indexedProd.hom.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).map f) (op (image a.1))
    (factorThruImage a.1)]
  rfl

end MatchingHom

/-- The explicit natural comparison from the chosen matching functor to the boundary power. -/
@[stacks 01GJ "matching object to boundary power"]
def matchingHom (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    matchingFunctor (C := C) k n ⟶
      Pi.diagonal (C := C) (BoundaryIndex k (n + 1)) where
  app := MatchingHom.app k n
  naturality := fun _ _ f ↦ MatchingHom.naturality k n f

namespace MatchingInv

/-- The explicit inverse comparison first reindexes boundary factors by `rankTopEquiv`, then
uses the right-Kan comparison from the bounded-rank power. -/
@[stacks 01GJ "boundary power to matching object component"]
noncomputable def app (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    (Pi.diagonal (C := C) (BoundaryIndex k (n + 1))).obj T ⟶
      (matchingFunctor (C := C) k n).obj T :=
  (Pi.diagonal.reindex (C := C) (rankTopEquiv k n)).app T ≫
    (rankComparison k n T).app (op ⦋n + 1⦌)

/-- The inverse matching comparison is natural in the repeated object. -/
@[stacks 01GJ "boundary power to matching object naturality"]
theorem naturality (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] {T T' : C} (f : T ⟶ T') :
    (Pi.diagonal (C := C) (BoundaryIndex k (n + 1))).map f ≫
        app k n T' =
      app k n T ≫ (matchingFunctor (C := C) k n).map f := by
  have h := NatTrans.congr_app (rankComparison_naturality k n f) (op ⦋n + 1⦌)
  change ((rankFunctor k n).map f).app (op ⦋n + 1⦌) ≫
    (rankComparison k n T').app (op ⦋n + 1⦌) =
    (rankComparison k n T).app (op ⦋n + 1⦌) ≫
      (matchingFunctor (C := C) k n).map f at h
  unfold app
  erw [← Category.assoc,
    (Pi.diagonal.reindex (C := C) (rankTopEquiv k n)).naturality f,
    Category.assoc]
  simp only [Category.assoc]
  erw [h]
  rfl

end MatchingInv

/-- The explicit natural comparison from the boundary power to the chosen matching functor. -/
@[stacks 01GJ "boundary power to matching object"]
noncomputable def matchingInv (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    Pi.diagonal (C := C) (BoundaryIndex k (n + 1)) ⟶
      matchingFunctor (C := C) k n where
  app := MatchingInv.app k n
  naturality := fun _ _ f ↦ MatchingInv.naturality k n f

namespace MatchingIso

/-- The forward matching comparison followed by the explicit inverse is the identity. -/
@[stacks 01GJ "matching comparison forward-inverse law"]
theorem hom_inv (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    matchingHom (C := C) k n ≫ matchingInv (C := C) k n =
      𝟙 (matchingFunctor (C := C) k n) := by
  apply NatTrans.ext
  funext T
  have h : MatchingHom.app k n T ≫
      (Pi.diagonal.reindex (C := C) (rankTopEquiv k n)).app T =
      (rankRetraction k n T).app (op ⦋n + 1⦌) := by
    apply Pi.hom_ext
    intro a
    erw [Category.assoc, Pi.diagonal.reindex_π, MatchingHom.app_π,
      RankRetraction.app_π]
    change matchingProjection k n T ((rankTopEquiv k n).symm (rankTopEquiv k n a)) = _
    erw [Equiv.symm_apply_apply]
    rfl
  change MatchingHom.app k n T ≫
    ((Pi.diagonal.reindex (C := C) (rankTopEquiv k n)).app T ≫
      (rankComparison k n T).app (op ⦋n + 1⦌)) = 𝟙 _
  erw [← Category.assoc, h]
  exact NatTrans.congr_app (rankRetraction_comparison k n T) _

/-- The explicit inverse matching comparison followed by the forward map is the identity. -/
@[stacks 01GJ "matching comparison inverse-forward law"]
theorem inv_hom (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    matchingInv (C := C) k n ≫ matchingHom (C := C) k n =
      𝟙 (Pi.diagonal (C := C) (BoundaryIndex k (n + 1))) := by
  apply NatTrans.ext
  funext T
  apply Pi.hom_ext
  intro alpha
  erw [NatTrans.comp_app, Category.assoc, MatchingHom.app_π]
  let a := (rankTopEquiv k n).symm alpha
  have hnat := (rankComparison k n T).naturality (image.ι a.1).op
  change ((Pi.diagonal.reindex (C := C) (rankTopEquiv k n)).app T ≫
    (rankComparison k n T).app (op ⦋n + 1⦌)) ≫
    (((cosk n).obj (object k T)).map (image.ι a.1).op ≫
      ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
        (op a.imageObject) ≫ Pi.π _ (factorThruImage a.1)) = _
  simp only [Category.assoc]
  erw [← Category.assoc ((rankComparison k n T).app (op ⦋n + 1⦌)), ← hnat]
  simp only [Category.assoc]
  erw [← Category.assoc ((rankComparison k n T).app (op (image a.1))),
    rankComparison_fac k n T a.imageObject]
  erw [RankTruncationComparison.app_π]
  erw [(Functor.indexedProd.map.π (rankIndexFunctor k n)
    ((Functor.const SimplexCategoryᵒᵖ).obj T) (image.ι a.1).op
    (RankIndex.low a.imageObject (factorThruImage a.1))).w]
  simp only [Functor.const_obj_map]
  erw [Category.comp_id, Pi.diagonal.reindex_π]
  change Pi.π (fun _ : BoundaryIndex k (n + 1) ↦ T)
    (rankTopEquiv k n (RankIndex.map (image.ι a.1)
      (RankIndex.low a.imageObject (factorThruImage a.1)))) =
    𝟙 _ ≫ Pi.π _ alpha
  rw [Category.id_comp]
  congr 1
  apply Subtype.ext
  exact image.fac a.1

end MatchingIso

/-- The chosen coskeleton matching functor is canonically the power indexed by
nonsurjective simplex maps.  Both directions are explicit: the forward map uses canonical
image factorizations, and the inverse uses the bounded-rank right-Kan comparison. -/
@[stacks 01GJ "matching object as a boundary-indexed power"]
noncomputable def matchingIso (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    matchingFunctor (C := C) k n ≅
      Pi.diagonal (C := C) (BoundaryIndex k (n + 1)) where
  hom := matchingHom k n
  inv := matchingInv k n
  hom_inv_id := MatchingIso.hom_inv k n
  inv_hom_id := MatchingIso.inv_hom k n

namespace MatchingIso

/-- The forward component of `matchingIso` is the explicit canonical-image comparison. -/
@[simp, stacks 01GJ "matching isomorphism forward component"]
theorem hom_app (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    (matchingIso (C := C) k n).hom.app T = MatchingHom.app k n T := rfl

/-- The inverse component of `matchingIso` is the bounded-rank right-Kan comparison. -/
@[simp, stacks 01GJ "matching isomorphism inverse component"]
theorem inv_app (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    (matchingIso (C := C) k n).inv.app T = MatchingInv.app k n T := rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Under `matchingIso`, the degree-`n + 1` coskeleton unit is the product projection from all
costandard indices to the nonsurjective indices. -/
@[stacks 01GJ "coskeleton unit under the boundary matching isomorphism"]
theorem unit (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] (T : C) :
    unitComponent k n T ≫ (matchingIso (C := C) k n).hom.app T =
      (Pi.diagonal.reindex (C := C) (boundaryInclusion k (n + 1))).app T := by
  apply Pi.hom_ext
  intro alpha
  erw [Category.assoc, hom_app, MatchingHom.app_π, Pi.diagonal.reindex_π]
  let a := (rankTopEquiv k n).symm alpha
  have htri := NatTrans.congr_app
    ((coskAdj n).left_triangle_components (object k T)) (op a.imageObject)
  change ((coskAdj n).unit.app (object k T)).app (op (image a.1)) ≫
    ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
      (op a.imageObject) = 𝟙 _ at htri
  have hnat := ((coskAdj n).unit.app (object k T)).naturality (image.ι a.1).op
  change ((coskAdj n).unit.app (object k T)).app (op ⦋n + 1⦌) ≫
    (((cosk n).obj (object k T)).map (image.ι a.1).op ≫
      ((coskAdj n).counit.app ((truncation n).obj (object k T))).app
        (op a.imageObject) ≫ Pi.π _ (factorThruImage a.1)) = _
  try simp only [Category.assoc]
  erw [← Category.assoc (((coskAdj n).unit.app (object k T)).app (op ⦋n + 1⦌)),
    ← hnat]
  try simp only [Category.assoc]
  erw [← Category.assoc (((coskAdj n).unit.app (object k T)).app (op (image a.1))),
    htri]
  simp only [Category.id_comp]
  erw [(Functor.indexedProd.map.π (coyoneda.obj (op ⦋k⦌))
    ((Functor.const SimplexCategoryᵒᵖ).obj T) (image.ι a.1).op
    (factorThruImage a.1)).w]
  simp only [Functor.const_obj_map]
  erw [Category.comp_id]
  change Pi.π (fun _ : Index k (n + 1) ↦ T)
    (factorThruImage a.1 ≫ image.ι a.1) =
      Pi.π (fun _ : Index k (n + 1) ↦ T) alpha.1
  erw [image.fac]
  rfl

end MatchingIso

/-- `IsProjection k n` is the proposition that the canonical matching isomorphism identifies
the degree-`n + 1` coskeleton unit with the boundary-index projection. -/
@[stacks 01GJ "canonical matching projection property"]
def IsProjection (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] : Prop :=
  ∀ T : C, unitComponent k n T ≫ (matchingIso (C := C) k n).hom.app T =
      (Pi.diagonal.reindex (C := C) (boundaryInclusion k (n + 1))).app T

/-- Equation 25.7.3.1 (Tag 01GJ): the degree-`n + 1` coskeleton unit of a costandard
simplicial power is functorially the projection onto the finite family of nonsurjective
simplex-map factors. -/
@[stacks 01GJ "finite projection description"]
theorem unit_isProjection (k n : ℕ) [HasFiniteProducts C]
    [Truncated.HasCoskeletons C n] :
    IsProjection (C := C) k n := by
  exact MatchingIso.unit k n

end CategoryTheory.SimplicialObject.CostandardPower
