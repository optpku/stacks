module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Over
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda.ULift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-target free-abelian Cech comparison

This leaf owns the Cech comparison for a family `family : ι → Over U`.  The simplicial object is
formed in `Over U` and is then sent to `C` by `FormalCoproduct.forgetOver U`; thus the carrier is
the presheaf complex built from genuine fibre products over `U`, without a global finite-product
assumption on `C`.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open AlgebraicTopology Simplicial

noncomputable section

universe w u v

namespace CategoryTheory.Cech.FreeAbelian

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}

/-- The degree-`n` index of a fixed-target Cech family. -/
abbrev index (family : ι → Over U) (n : ℕ) [HasIteratedFiberProducts family] :=
  (familyCech family).obj (op (SimplexCategory.mk n)) |>.I

/-- The underlying object of a degree-`n` fixed-target Cech intersection. -/
abbrev intersection (family : ι → Over U) [HasIteratedFiberProducts family]
    (n : ℕ) (i : index family n) : C :=
  ((familyCech family).obj (op (SimplexCategory.mk n))).obj i |>.left

/-- The free-abelian Cech cover chain complex attached to a fixed-target family.  The `forgetOver`
step records fibre products over `U` in presheaves on `C`. -/
@[stacks 03AS "fixed-target free-abelian Cech cover complex"]
abbrev coverComplex (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] :
    ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ℕ :=
  (alternatingFaceMapComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
    (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
        (FreeAbelianYoneda.ULift.functor.{u, v, u}))

/-- Partition the actual generators over a test object by their composite to `U`.
The inverse simply forgets the slice structure; in particular empty fibres remain empty. -/
def sectionFiberEquiv (family : ι → Over U) [HasIteratedFiberProducts family]
    (V : C) (n : ℕ) :
    (Σ i : index family n, V ⟶ intersection family n i) ≃
      (Σ φ : V ⟶ U, Σ i : index family n,
        Over.mk φ ⟶ ((familyCech family).obj (op (SimplexCategory.mk n))).obj i) where
  toFun t := ⟨t.2 ≫ (((familyCech family).obj (op (SimplexCategory.mk n))).obj t.1).hom,
    t.1, Over.homMk t.2⟩
  invFun t := ⟨t.2.1, t.2.2.left⟩
  left_inv _ := rfl
  right_inv t := by
    rcases t with ⟨φ, i, f⟩
    have aux (g : V ⟶ intersection family n i) (ψ : V ⟶ U)
        (h : g ≫ (((familyCech family).obj (op (SimplexCategory.mk n))).obj i).hom = ψ) :
        (⟨g ≫ (((familyCech family).obj (op (SimplexCategory.mk n))).obj i).hom,
          i, Over.homMk g⟩ : Σ φ : V ⟶ U, Σ i : index family n,
          Over.mk φ ⟶ ((familyCech family).obj (op (SimplexCategory.mk n))).obj i) =
        ⟨ψ, i, Over.homMk g h⟩ := by
      subst ψ
      rfl
    exact aux f.left φ (Over.w f)

/-- The fibre indexed by `φ` consists of tuples of lifts of that same actual morphism. -/
def fiberSectionsEquiv (family : ι → Over U) [HasIteratedFiberProducts family]
    {V : C} (φ : V ⟶ U) (n : ℕ) :
    (Σ i : index family n,
      Over.mk φ ⟶ ((familyCech family).obj (op (SimplexCategory.mk n))).obj i) ≃
      (Fin (n + 1) → Σ i : ι, Over.mk φ ⟶ family i) :=
  familyPowerSectionsEquiv family (Over.mk φ) n

/-- On a slice morphism the fibre label is its supplied structure map. -/
@[simp]
theorem sectionFiberEquiv_slice_generator (family : ι → Over U)
    [HasIteratedFiberProducts family] {V : C} (φ : V ⟶ U) (n : ℕ)
    (i : index family n)
    (f : Over.mk φ ⟶ ((familyCech family).obj (op (SimplexCategory.mk n))).obj i) :
    sectionFiberEquiv family V n ⟨i, f.left⟩ = ⟨φ, i, f⟩ :=
  (sectionFiberEquiv family V n).apply_symm_apply ⟨φ, i, f⟩

/-- Every reindexing map stays within the actual fibre and becomes tuple reindexing. -/
theorem fiberSectionsEquiv_reindex (family : ι → Over U) [HasIteratedFiberProducts family]
    {V : C} (φ : V ⟶ U) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (t : Σ i : index family q,
      Over.mk φ ⟶ ((familyCech family).obj (op (SimplexCategory.mk q))).obj i) :
    fiberSectionsEquiv family φ p
        ⟨(familyMapPower family g).f t.1, t.2 ≫ (familyMapPower family g).φ t.1⟩ =
      (fiberSectionsEquiv family φ q t) ∘ g :=
  familyPowerSectionsEquiv_reindex family (Over.mk φ) g t

/-- The lifted generators split into tuples of lifts of their actual composite to `U`. -/
def sectionFiberTupleEquiv (family : ι → Over U) [HasIteratedFiberProducts family] (V : C) (n : ℕ) :
    (Σ i : index family n, ULift.{u} (V ⟶ intersection family n i)) ≃
      (Σ φ : V ⟶ U, Fin (n + 1) → ULift.{u} (Σ i : ι, Over.mk φ ⟶ family i)) :=
  (Equiv.sigmaCongrRight (fun _ ↦ Equiv.ulift.{u, v})).trans
    ((sectionFiberEquiv family V n).trans
      (Equiv.sigmaCongrRight (fun φ ↦
        (fiberSectionsEquiv family φ n).trans
          (Equiv.piCongrRight (fun _ ↦ Equiv.ulift.{u, max w v}.symm)))))


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A tuple formed from a slice morphism retains its prescribed fibre label. -/
theorem sectionFiberTupleEquiv_slice_generator (family : ι → Over U)
    [HasIteratedFiberProducts family] {V : C} (φ : V ⟶ U) (n : ℕ)
    (t : Σ i : index family n, Over.mk φ ⟶ (familyPower family n).obj i) :
    sectionFiberTupleEquiv family V n ⟨t.1, ULift.up t.2.left⟩ =
      ⟨φ, fun a ↦ ULift.up (fiberSectionsEquiv family φ n t a)⟩ := by
  change (Equiv.sigmaCongrRight (fun φ : V ⟶ U ↦
      (fiberSectionsEquiv family φ n).trans
        (Equiv.piCongrRight (fun _ ↦ Equiv.ulift.{u, max w v}.symm))))
      (sectionFiberEquiv family V n ⟨t.1, t.2.left⟩) = _
  rw [sectionFiberEquiv_slice_generator]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fibre label is unchanged by reindexing, and the tuple is precomposed. -/
theorem sectionFiberTupleEquiv_reindex (family : ι → Over U)
    [HasIteratedFiberProducts family] (V : C) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1))
    (t : Σ i : index family q, ULift.{u} (V ⟶ intersection family q i)) :
    sectionFiberTupleEquiv family V p
        ⟨(familyMapPower family g).f t.1,
          ULift.up (t.2.down ≫ ((familyMapPower family g).φ t.1).left)⟩ =
      let a := sectionFiberTupleEquiv family V q t
      ⟨a.1, a.2 ∘ g⟩ := by
  rcases t with ⟨i, ⟨f⟩⟩
  let φ := f ≫ ((familyPower family q).obj i).hom
  let t : Σ i : index family q, Over.mk φ ⟶ (familyPower family q).obj i :=
    ⟨i, Over.homMk f⟩
  change sectionFiberTupleEquiv family V p
      ⟨(familyMapPower family g).f t.1, ULift.up (t.2 ≫ (familyMapPower family g).φ t.1).left⟩ =
    let a := sectionFiberTupleEquiv family V q ⟨t.1, ULift.up t.2.left⟩
    ⟨a.1, a.2 ∘ g⟩
  rw [sectionFiberTupleEquiv_slice_generator family φ p
    ⟨(familyMapPower family g).f t.1, t.2 ≫ (familyMapPower family g).φ t.1⟩,
    sectionFiberTupleEquiv_slice_generator family φ q t]
  rw [fiberSectionsEquiv_reindex]
  rfl

/-- The coefficient presheaf functor for the fixed-target Cech nerve. -/
abbrev cochainFunctor (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasProducts AddCommGrpCat.{max u v}] :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤ CochainComplex AddCommGrpCat.{max u v} ℕ :=
  restrictPresheafToOver U ⋙
    FormalCoproduct.cochainComplexFunctor (A := AddCommGrpCat.{max u v}) (familyCech family)

/-- The cochain functor represented by the free-abelian Cech cover complex. -/
@[stacks 03AS "fixed-target represented Hom cochain functor"]
abbrev homFunctor (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤ CochainComplex AddCommGrpCat.{max u v} ℕ :=
  (((preadditiveCoyoneda.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (coverComplex family).op).asFunctor)

/-- The free-abelian representable summand at one fixed-target intersection. -/
abbrev summand (family : ι → Over U) [HasIteratedFiberProducts family]
    (n : ℕ) (i : index family n) : Cᵒᵖ ⥤ AddCommGrpCat.{max u v} :=
  FreeAbelianYoneda.ULift.obj.{u, v, u} (intersection family n i)

/-- The component of the Hom-to-Cech comparison on one fixed-target intersection. -/
def degreeComparisonComponentToFun (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) (i : index family n) :
    ((coverComplex family).X n ⟶ F) → F.obj (op (intersection family n i)) :=
  fun α ↦
    (Sigma.ι (fun i : index family n ↦ summand family n i) i ≫ α).app
      (op (intersection family n i))
      (FreeAbelianGroup.of (ULift.up (𝟙 (intersection family n i))))

/-- Zero preservation for the fixed-target comparison component. -/
theorem degreeComparisonComponentToFun_map_zero (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) (i : index family n) :
    degreeComparisonComponentToFun family F n i 0 = 0 := by
  rfl

/-- Additivity of the fixed-target comparison component. -/
theorem degreeComparisonComponentToFun_map_add (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) (i : index family n)
    (α β : (coverComplex family).X n ⟶ F) :
    degreeComparisonComponentToFun family F n i (α + β) =
      degreeComparisonComponentToFun family F n i α + degreeComparisonComponentToFun family F n i β := by
  rfl

/-- The additive comparison map at one fixed-target intersection. -/
def degreeComparisonComponent (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) (i : index family n) :
    AddCommGrpCat.of ((coverComplex family).X n ⟶ F) ⟶
      F.obj (op (intersection family n i)) :=
  AddCommGrpCat.ofHom
    { toFun := degreeComparisonComponentToFun family F n i
      map_zero' := degreeComparisonComponentToFun_map_zero family F n i
      map_add' := degreeComparisonComponentToFun_map_add family F n i }

/-- The degreewise Hom-to-Cech comparison. -/
@[stacks 03AS "fixed-target degreewise Hom-to-Cech comparison"]
def degreeComparison (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    ((homFunctor family).obj F).X n ⟶ ((cochainFunctor family).obj F).X n :=
  Pi.lift (fun i : index family n ↦ degreeComparisonComponent family F n i)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison glues the free-abelian Yoneda maps from the coproduct
summands.  It uses the explicit inverse of `homAddEquiv`, not an admitted
invertibility assertion about `degreeComparison`. -/
def degreeComparisonInverse (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    ((cochainFunctor family).obj F).X n ⟶ ((homFunctor family).obj F).X n :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ Sigma.desc (fun i : index family n ↦
        (FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F).symm
          (Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i x))
      map_zero' := by
        apply Sigma.hom_ext
        intro i
        change Sigma.ι (fun i : index family n ↦ summand family n i) i ≫
          Sigma.desc _ = Sigma.ι _ i ≫ 0
        rw [Sigma.ι_desc, comp_zero]
        rw [(Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i).hom.map_zero]
        exact (FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F).symm.map_zero
      map_add' := by
        intro x y
        apply Sigma.hom_ext
        intro i
        change Sigma.ι (fun i : index family n ↦ summand family n i) i ≫
          Sigma.desc _ = Sigma.ι _ i ≫ (Sigma.desc _ + Sigma.desc _)
        rw [Sigma.ι_desc]
        rw [(Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i).hom.map_add]
        rw [AddEquiv.map_add, Preadditive.comp_add, Sigma.ι_desc, Sigma.ι_desc] }

/-- The inverse comparison on a coproduct summand is the proved canonical Yoneda lift of
that intersection's projected section. This exposes the actual inverse formula. -/
theorem degreeComparisonInverse_ι (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ)
    (x : ((cochainFunctor family).obj F).X n) (i : index family n) :
    Sigma.ι (fun i : index family n ↦ summand family n i) i ≫
      degreeComparisonInverse family F n x =
        (FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F).symm
          (Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i x) :=
  Sigma.ι_desc _ _

/-- Projecting the comparison recovers Yoneda evaluation on a coproduct summand. -/
theorem degreeComparison_π_apply (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ)
    (α : (coverComplex family).X n ⟶ F) (i : index family n) :
    Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i
        (degreeComparison family F n α) =
      FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F
        (Sigma.ι (fun i : index family n ↦ summand family n i) i ≫ α) := by
  change ((Pi.lift (fun i : index family n ↦ degreeComparisonComponent family F n i)) ≫
    Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i) α = _
  rw [Pi.lift_π]
  rfl

/-- The degreewise comparison with its explicit inverse. -/
def degreeComparisonIso (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    ((homFunctor family).obj F).X n ≅ ((cochainFunctor family).obj F).X n where
  hom := degreeComparison family F n
  inv := degreeComparisonInverse family F n
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    ext α
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun i : index family n ↦ summand family n i) i ≫
      Sigma.desc _ = Sigma.ι (fun i : index family n ↦ summand family n i) i ≫ α
    rw [Sigma.ι_desc]
    change (FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F).symm
      (Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i
        (degreeComparison family F n α)) = _
    rw [degreeComparison_π_apply, AddEquiv.symm_apply_apply]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    apply AddCommGrpCat.hom_ext
    ext x
    change Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i
        (degreeComparison family F n (degreeComparisonInverse family F n x)) =
      Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i x
    rw [degreeComparison_π_apply]
    change FreeAbelianYoneda.ULift.homAddEquiv (intersection family n i) F
      (Sigma.ι (fun i : index family n ↦ summand family n i) i ≫ Sigma.desc _) = _
    rw [Sigma.ι_desc, AddEquiv.apply_symm_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit Hom/sections formula commutes with every map of the Čech nerve. -/
theorem degreeComparison_map {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (i j : ℕ)
    (f : SimplexCategory.mk i ⟶ SimplexCategory.mk j) :
    degreeComparison family F i ≫
        ((FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
          ((restrictPresheafToOver U).obj F)).map f =
      (preadditiveCoyoneda.map
        (((familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
          (FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
            FreeAbelianYoneda.ULift.functor).map f.op).op)).app F ≫
        degreeComparison family F j := by
  apply Pi.hom_ext
  intro k
  apply AddCommGrpCat.hom_ext
  ext α
  change ((degreeComparison family F i ≫
      Pi.lift (fun k : index family j ↦
        Pi.π (fun k : index family i ↦ F.obj (op (intersection family i k)))
          (((familyCech family).map f.op).f k) ≫
        F.map ((((familyCech family).map f.op).φ k).left.op))) ≫
      Pi.π (fun k : index family j ↦ F.obj (op (intersection family j k))) k) α = _
  rw [Category.assoc, Pi.lift_π]
  change F.map ((((familyCech family).map f.op).φ k).left.op)
      (Pi.π (fun k : index family i ↦ F.obj (op (intersection family i k)))
        (((familyCech family).map f.op).f k) (degreeComparison family F i α)) =
    Pi.π (fun k : index family j ↦ F.obj (op (intersection family j k))) k
      (degreeComparison family F j
        (((familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
          (FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
            FreeAbelianYoneda.ULift.functor).map f.op) ≫ α))
  rw [degreeComparison_π_apply, degreeComparison_π_apply]
  change _ = FreeAbelianYoneda.ULift.homAddEquiv _ F
    (Sigma.ι (fun k : index family j ↦ summand family j k) k ≫ (Sigma.desc _) ≫ α)
  rw [← Category.assoc, Sigma.ι_desc]
  rw [Category.assoc]
  exact (FreeAbelianYoneda.ULift.homAddEquiv_naturality _ F _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Differential compatibility of the degreewise fixed-target comparison. -/
theorem degreeComparison_comm (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      degreeComparison family F i ≫ ((cochainFunctor family).obj F).d i j =
        ((homFunctor family).obj F).d i j ≫ degreeComparison family F j := by
  intro i j hij
  obtain rfl : i + 1 = j := hij
  change degreeComparison family F i ≫
      (AlternatingCofaceMapComplex.obj
        ((FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
          ((restrictPresheafToOver U).obj F))).d i (i + 1) =
    (preadditiveYoneda.obj F).map ((coverComplex family).d (i + 1) i).op ≫
      degreeComparison family F (i + 1)
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d]
  simp only [coverComplex, alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  simp only [AlternatingCofaceMapComplex.objD, Preadditive.comp_sum,
    Preadditive.comp_zsmul, op_sum, op_zsmul, Functor.map_sum,
    Functor.map_zsmul, Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  exact degreeComparison_map family F i (i + 1) (SimplexCategory.δ a)

/-- The fixed-target degreewise comparison is invertible. -/
@[stacks 03AS "fixed-target degreewise comparison is invertible"]
instance degreeComparison_isIso (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    IsIso (degreeComparison family F n) :=
  (degreeComparisonIso family F n).isIso_hom

/-- The fixed-target comparison as a morphism of cochain complexes. -/
def comparisonApp (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    (homFunctor family).obj F ⟶ (cochainFunctor family).obj F :=
  HomologicalComplex.Hom.mk (fun n ↦ degreeComparison family F n) (degreeComparison_comm family F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the fixed-target comparison in the coefficient presheaf. -/
theorem comparisonApp_natural (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}} (φ : F ⟶ G) :
    (homFunctor family).map φ ≫ comparisonApp family G =
      comparisonApp family F ≫ (cochainFunctor family).map φ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Pi.hom_ext
  intro i
  change (((homFunctor family).map φ).f n ≫ degreeComparison family G n) ≫ Pi.π _ i =
    (degreeComparison family F n ≫ Limits.Pi.map
      (f := fun i : index family n ↦ F.obj (op (intersection family n i)))
      (g := fun i : index family n ↦ G.obj (op (intersection family n i)))
      (fun i ↦ φ.app (op (intersection family n i)))) ≫ Pi.π _ i
  rw [Category.assoc, Category.assoc, Pi.map_π]
  apply AddCommGrpCat.hom_ext
  ext α
  change Pi.π (fun i : index family n ↦ G.obj (op (intersection family n i))) i
      (degreeComparison family G n (α ≫ φ)) =
    φ.app (op (intersection family n i))
      (Pi.π (fun i : index family n ↦ F.obj (op (intersection family n i))) i
        (degreeComparison family F n α))
  rw [degreeComparison_π_apply, degreeComparison_π_apply]
  rfl

/-- The natural fixed-target Hom-to-Cech comparison. -/
@[stacks 03AS "fixed-target natural Hom-to-Cech comparison"]
def comparison (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}] :
    homFunctor family ⟶ cochainFunctor family where
  app := comparisonApp family
  naturality := fun _ _ φ ↦ comparisonApp_natural family φ

/-- The natural fixed-target comparison is invertible. -/
@[stacks 03AS "fixed-target natural comparison is invertible"]
instance comparison_isIso (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}] : IsIso (comparison family) := by
  letI (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
      IsIso ((comparisonApp family F).f n) := degreeComparison_isIso family F n
  letI (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
      IsIso ((comparison family).app F) :=
    HomologicalComplex.Hom.isIso_of_components (comparisonApp family F)
  exact NatIso.isIso_of_isIso_app (comparison family)

/-- The fixed-target comparison at a coefficient presheaf is invertible. -/
instance comparisonApp_isIso (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) : IsIso (comparisonApp family F) := by
  letI (n : ℕ) : IsIso ((comparisonApp family F).f n) := degreeComparison_isIso family F n
  exact HomologicalComplex.Hom.isIso_of_components (comparisonApp family F)

/-- The fixed-target Hom-to-Cech comparison isomorphism at a coefficient presheaf. -/
noncomputable def comparisonAppIso (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    (homFunctor family).obj F ≅ (cochainFunctor family).obj F :=
  HomologicalComplex.Hom.isoOfComponents (degreeComparisonIso family F)
    (degreeComparison_comm family F)

/-- The forward map is the original canonical comparison. -/
@[simp]
theorem comparisonAppIso_hom (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    (comparisonAppIso family F).hom = comparisonApp family F := rfl

/-- The inverse in each degree is the coproduct of the Yoneda maps of the sections. -/
@[simp]
theorem comparisonAppIso_inv_f (family : ι → Over U) [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [Limits.HasProducts AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    (comparisonAppIso family F).inv.f n = degreeComparisonInverse family F n := rfl

/-! After raising coefficients, evaluation decomposes canonically as the coproduct of
free tuple complexes indexed by the actual arrows `V ⟶ U`. The two maps below are defined
on generators. Raising coefficients accommodates any universe of family indices without
adding a coproduct assumption to the public vanishing theorem. -/
namespace FiberDecomposition

variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]

/-- The evaluated free-abelian Čech object, with coefficients raised to accommodate the index universe. -/
abbrev originalSimplicial (V : C) : SimplicialObject AddCommGrpCat.{max w u v} :=
  familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
      FreeAbelianYoneda.ULift.functor.{u, v, u} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V) ⋙
    AddCommGrpCat.uliftFunctor.{w, max u v}

/-- A degree of the raised evaluation of the original-site complex. -/
abbrev X (V : C) (n : ℕ) := (originalSimplicial family V).obj (op ⦋n⦌)

/-- The raised evaluation of the original coproduct injection. -/
def inclusion (V : C) (n : ℕ) (i : index family n) :
    AddCommGrpCat.uliftFunctor.{w, max u v}.obj ((summand family n i).obj (op V)) ⟶
      X family V n :=
  AddCommGrpCat.uliftFunctor.map ((Sigma.ι (summand family n) i).app (op V))

/-- The original degree as a cofan of raised free representable summands. -/
def cofan (V : C) (n : ℕ) :
    Cofan (fun i : index family n ↦
      AddCommGrpCat.uliftFunctor.{w, max u v}.obj ((summand family n i).obj (op V))) :=
  Cofan.mk (X family V n) (inclusion family V n)

/-- Evaluation and coefficient raising preserve the given coproduct. -/
def isColimit (V : C) (n : ℕ) : IsColimit (cofan family V n) :=
  (Cofan.isColimitMapCoconeEquiv
    (((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
      AddCommGrpCat.uliftFunctor.{w, max u v})
    (summand family n) (Cofan.mk _ (Sigma.ι (summand family n))))
    (isColimitOfPreserves _ (coproductIsCoproduct (summand family n)))

/-- The original generator associated to an actual arrow into a selected intersection. -/
def generator (V : C) (n : ℕ) (i : index family n)
    (f : ULift.{u} (V ⟶ intersection family n i)) : X family V n :=
  inclusion family V n i (ULift.up (FreeAbelianGroup.of f))

/-- Maps from an evaluated degree are determined by its intersection generators. -/
theorem hom_ext (V : C) (n : ℕ) {A : AddCommGrpCat.{max w u v}}
    (a b : X family V n ⟶ A)
    (h : ∀ i f, a (generator family V n i f) = b (generator family V n i f)) : a = b := by
  apply Cofan.IsColimit.hom_ext (isColimit family V n)
  intro i
  have h' :
      (a.hom.comp (inclusion family V n i).hom).comp AddEquiv.ulift.symm.toAddMonoidHom =
      (b.hom.comp (inclusion family V n i).hom).comp AddEquiv.ulift.symm.toAddMonoidHom := by
    apply FreeAbelianGroup.lift_ext
    exact h i
  apply AddCommGrpCat.hom_ext
  ext ⟨x⟩
  exact DFunLike.congr_fun h' x

/-- All lifts of the actual morphism `φ` to members of the family, in the raised universe. -/
abbrev Lift (V : C) (φ : V ⟶ U) := ULift.{u} (Σ i : ι, Over.mk φ ⟶ family i)
/-- The fibre over `φ`, identified with the free tuple object in `SliceContraction`. -/
abbrev fiberSimplicial (V : C) (φ : V ⟶ U) :=
  SliceContraction.tuples (Lift family V φ) ⋙ AddCommGrpCat.free
/-- The free abelian group on tuples in one actual fibre. -/
abbrev fiberX (V : C) (n : ℕ) (φ : V ⟶ U) := (fiberSimplicial family V φ).obj (op ⦋n⦌)

/-- The diagram of fibre simplicial groups, indexed by actual morphisms `V ⟶ U`. -/
def diagram (V : C) : SimplicialObject ((Discrete (V ⟶ U)) ⥤ AddCommGrpCat.{max w u v}) where
  obj n := Discrete.functor (fun φ ↦ (fiberSimplicial family V φ).obj n)
  map f := Discrete.natTrans (fun φ ↦ (fiberSimplicial family V φ.as).map f)
  map_id n := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial family V φ.as).map_id n
  map_comp f g := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial family V φ.as).map_comp f g

/-- The degreewise coproduct of all actual fibres. -/
abbrev totalSimplicial (V : C) : SimplicialObject AddCommGrpCat.{max w u v} :=
  diagram family V ⋙ colim
/-- One degree of the coproduct of the fibre complexes. -/
abbrev totalX (V : C) (n : ℕ) := (totalSimplicial family V).obj (op ⦋n⦌)

/-- A free generator in the summand with the specified actual fibre label. -/
def totalGenerator (V : C) (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift family V φ) : totalX family V n :=
  Sigma.ι (fiberX family V n) a.1 (FreeAbelianGroup.of a.2)

/-- Split an intersection summand by the actual composites of its free generators. -/
def degreeHomComponent (V : C) (n : ℕ) (i : index family n) :
    AddCommGrpCat.uliftFunctor.{w, max u v}.obj ((summand family n i).obj (op V)) ⟶
      totalX family V n :=
  AddCommGrpCat.ofHom
    ((FreeAbelianGroup.lift (fun f : ULift.{u} (V ⟶ intersection family n i) ↦
      totalGenerator family V n (sectionFiberTupleEquiv family V n ⟨i, f⟩))).comp
      AddEquiv.ulift.toAddMonoidHom)

/-- The degreewise fibre decomposition, defined by the coproduct universal property. -/
def degreeHom (V : C) (n : ℕ) : X family V n ⟶ totalX family V n :=
  Cofan.IsColimit.desc (isColimit family V n) (degreeHomComponent family V n)

/-- A tuple of lifts induces the universal morphism into its selected intersection. -/
def degreeInvComponent (V : C) (n : ℕ) (φ : V ⟶ U) :
    fiberX family V n φ ⟶ X family V n :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun r ↦
    let a := (sectionFiberTupleEquiv family V n).symm ⟨φ, r⟩
    generator family V n a.1 a.2))

/-- Forget the fibre label after constructing the arrow into the selected intersection. -/
def degreeInv (V : C) (n : ℕ) : totalX family V n ⟶ X family V n :=
  Sigma.desc (degreeInvComponent family V n)

/-- The forward decomposition sends each generator to its actual fibre and projection tuple. -/
@[simp] theorem degreeHom_generator (V : C) (n : ℕ) (i : index family n)
    (f : ULift.{u} (V ⟶ intersection family n i)) :
    degreeHom family V n (generator family V n i f) =
      totalGenerator family V n (sectionFiberTupleEquiv family V n ⟨i, f⟩) := by
  have h := ConcreteCategory.congr_hom
    (Cofan.IsColimit.fac (isColimit family V n) (degreeHomComponent family V n) i)
      (ULift.up (FreeAbelianGroup.of f))
  change _ = FreeAbelianGroup.lift (fun f : ULift.{u} (V ⟶ intersection family n i) ↦
    totalGenerator family V n (sectionFiberTupleEquiv family V n ⟨i, f⟩))
      (FreeAbelianGroup.of f) at h
  rw [FreeAbelianGroup.lift_apply_of] at h
  exact h

/-- The inverse decomposition applies the explicit inverse of the tuple-of-lifts equivalence. -/
@[simp] theorem degreeInv_totalGenerator (V : C) (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift family V φ) :
    degreeInv family V n (totalGenerator family V n a) =
      generator family V n ((sectionFiberTupleEquiv family V n).symm a).1
        ((sectionFiberTupleEquiv family V n).symm a).2 := by
  have h := ConcreteCategory.congr_hom (Sigma.ι_desc (degreeInvComponent family V n) a.1)
    (FreeAbelianGroup.of a.2)
  change _ = FreeAbelianGroup.lift (fun r ↦
    let b := (sectionFiberTupleEquiv family V n).symm ⟨a.1, r⟩
    generator family V n b.1 b.2) (FreeAbelianGroup.of a.2) at h
  rw [FreeAbelianGroup.lift_apply_of] at h
  exact h

/-- The degreewise decomposition, with both maps specified on generators. -/
def degreeIso (V : C) (n : ℕ) : X family V n ≅ totalX family V n where
  hom := degreeHom family V n
  inv := degreeInv family V n
  hom_inv_id := by
    apply hom_ext family V n
    intro i f
    change degreeInv family V n (degreeHom family V n (generator family V n i f)) = _
    rw [degreeHom_generator, degreeInv_totalGenerator, Equiv.symm_apply_apply]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro φ
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro r
    change degreeHom family V n (degreeInv family V n (totalGenerator family V n ⟨φ, r⟩)) = _
    rw [degreeInv_totalGenerator, degreeHom_generator]
    change totalGenerator family V n
      ((sectionFiberTupleEquiv family V n) ((sectionFiberTupleEquiv family V n).symm ⟨φ, r⟩)) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- The original-site map induced by reindexing the selected intersections. -/
abbrev mapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    X family V q ⟶ X family V p :=
  (((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
    AddCommGrpCat.uliftFunctor.{w, max u v}).map
    (((FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})).obj
      FreeAbelianYoneda.ULift.functor.{u, v, u}).map
      ((FormalCoproduct.forgetOver U).map (familyMapPower family g)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reindexing an original generator composes its arrow with the canonical product map. -/
theorem mapPower_generator (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (i : index family q) (f : ULift.{u} (V ⟶ intersection family q i)) :
    mapPower family V g (generator family V q i f) =
      generator family V p (i ∘ g)
        (ULift.up (f.down ≫ ((familyMapPower family g).φ i).left)) := by
  have h : inclusion family V q i ≫ mapPower family V g =
      AddCommGrpCat.uliftFunctor.{w, max u v}.map
        ((FreeAbelianYoneda.ULift.map ((familyMapPower family g).φ i).left).app (op V)) ≫
          inclusion family V p (i ∘ g) := by
    change (((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
      AddCommGrpCat.uliftFunctor.{w, max u v}).map (Sigma.ι _ i) ≫
        (((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
          AddCommGrpCat.uliftFunctor.{w, max u v}).map (Sigma.desc _) = _
    rw [← Functor.map_comp, Sigma.ι_desc]
    rfl
  exact ConcreteCategory.congr_hom h (ULift.up (FreeAbelianGroup.of f))

/-- Reindex the tuple in each fibre while retaining the actual morphism `V ⟶ U`. -/
def totalMapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    totalX family V q ⟶ totalX family V p :=
  Sigma.desc (fun φ ↦ AddCommGrpCat.free.map (↾fun r ↦ r ∘ g) ≫
    Sigma.ι (fiberX family V p) φ)

omit [HasIteratedFiberProducts family]
  [HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] in
/-- Reindexing on the fibre coproduct acts by precomposition on each generating tuple. -/
@[simp] theorem totalMapPower_generator (V : C) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1))
    (a : Σ φ : V ⟶ U, Fin (q + 1) → Lift family V φ) :
    totalMapPower family V g (totalGenerator family V q a) =
      totalGenerator family V p ⟨a.1, a.2 ∘ g⟩ := by
  have h := ConcreteCategory.congr_hom
    (Sigma.ι_desc (fun φ : V ⟶ U ↦ AddCommGrpCat.free.map
      (↾fun r : Fin (q + 1) → Lift family V φ ↦ r ∘ g) ≫ Sigma.ι (fiberX family V p) φ) a.1)
    (FreeAbelianGroup.of a.2)
  change _ = Sigma.ι (fiberX family V p) a.1
    (FreeAbelianGroup.map (fun r ↦ r ∘ g) (FreeAbelianGroup.of a.2)) at h
  rw [FreeAbelianGroup.map_of_apply] at h
  exact h

/-- The explicit degreewise decomposition intertwines every reindexing map. -/
theorem degreeHom_mapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    degreeHom family V q ≫ totalMapPower family V g =
      mapPower family V g ≫ degreeHom family V p := by
  apply hom_ext family V q
  intro i f
  change totalMapPower family V g (degreeHom family V q (generator family V q i f)) =
    degreeHom family V p (mapPower family V g (generator family V q i f))
  rw [degreeHom_generator, totalMapPower_generator, mapPower_generator, degreeHom_generator]
  exact congrArg (totalGenerator family V p)
    (sectionFiberTupleEquiv_reindex family V g ⟨i, f⟩).symm

omit [HasIteratedFiberProducts family]
  [HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] in
/-- The coproduct simplicial map is the explicit fibrewise reindexing map. -/
theorem totalSimplicial_map (V : C) {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    (totalSimplicial family V).map f = totalMapPower family V f.unop.toOrderHom := by
  apply Sigma.hom_ext
  intro φ
  change colimit.ι ((diagram family V).obj a) (Discrete.mk φ) ≫
    colim.map ((diagram family V).map f) = Sigma.ι (fiberX family V a.unop.len) φ ≫ Sigma.desc _
  rw [colimit.ι_map, Sigma.ι_desc]
  rfl

/-- The generator decomposition and its explicit inverse form a simplicial isomorphism. -/
def simplicialIso (V : C) : originalSimplicial family V ≅ totalSimplicial family V :=
  NatIso.ofComponents (fun n ↦ degreeIso family V n.unop.len) (by
    intro a b f
    symm
    change degreeHom family V a.unop.len ≫ (totalSimplicial family V).map f =
      mapPower family V f.unop.toOrderHom ≫ degreeHom family V b.unop.len
    rw [totalSimplicial_map family V f]
    exact degreeHom_mapPower family V f.unop.toOrderHom)

/-- The coproduct of the free tuple chain complexes of the actual fibres. -/
abbrev totalComplex (V : C) :=
  (alternatingFaceMapComplex AddCommGrpCat.{max w u v}).obj (totalSimplicial family V)

/-- The decomposition as a chain isomorphism, induced by the explicit simplicial isomorphism. -/
abbrev chainIso (V : C) :=
  (alternatingFaceMapComplex AddCommGrpCat.{max w u v}).mapIso (simplicialIso family V)

omit [HasIteratedFiberProducts family]
  [HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] in
/-- Each fibre contracts or is zero; exact coproducts preserve its positive exactness. -/
theorem totalComplex_exactAt_succ (V : C) (n : ℕ) :
    (totalComplex family V).ExactAt (n + 1) := by
  letI : AB4OfSize.{v} AddCommGrpCat.{max w u v} := AB4OfSize_shrink.{v, max w u v} _
  let hE : JointlyReflectIsomorphisms (fun φ : Discrete (V ⟶ U) ↦
      (evaluation (Discrete (V ⟶ U)) AddCommGrpCat.{max w u v}).obj φ) :=
    { isIso η hη := by
        letI : ∀ φ, IsIso (η.app φ) := hη
        exact NatIso.isIso_of_isIso_app η }
  have hd : ((alternatingFaceMapComplex _).obj (diagram family V)).ExactAt (n + 1) := by
    apply (hE.exactAt_iff _ _).2
    intro φ
    change ((alternatingFaceMapComplex _ ⋙
      ((evaluation _ _).obj φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (diagram family V)).ExactAt (n + 1)
    rw [map_alternatingFaceMapComplex]
    exact SliceContraction.tupleComplex_exactAt_succ (Lift family V φ.as) n
  have h := hd.map (colim (J := Discrete (V ⟶ U)) (C := AddCommGrpCat.{max w u v}))
  change ((alternatingFaceMapComplex _ ⋙
    (colim (J := Discrete (V ⟶ U)) (C := AddCommGrpCat.{max w u v})).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (diagram family V)).ExactAt (n + 1) at h
  rw [map_alternatingFaceMapComplex] at h
  exact h

/-- Transfer positive exactness through the explicit chain decomposition. -/
theorem original_exactAt_succ (V : C) (n : ℕ) :
    ((alternatingFaceMapComplex _).obj (originalSimplicial family V)).ExactAt (n + 1) :=
  (totalComplex_exactAt_succ family V n).of_iso (chainIso family V).symm

/-- Evaluation of the original complex followed by the fully faithful coefficient lift. -/
abbrev raisedEvaluation (V : C) :=
  ((((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
    AddCommGrpCat.uliftFunctor.{w, max u v}).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (coverComplex family)

/-- The additive evaluation and coefficient lift commute with alternating face maps. -/
theorem raisedEvaluation_eq (V : C) : raisedEvaluation family V =
    (alternatingFaceMapComplex AddCommGrpCat.{max w u v}).obj (originalSimplicial family V) := by
  change ((alternatingFaceMapComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⋙
    (((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op V)) ⋙
      AddCommGrpCat.uliftFunctor.{w, max u v}).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj _) = _
  rw [map_alternatingFaceMapComplex]
  rfl

end FiberDecomposition

/-- The fixed-target free-abelian Cech cover complex is exact in positive degrees. -/
@[stacks 03AT "fixed-target free-abelian Cech homology vanishing"]
theorem coverComplex_homology_isZero_succ (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (i : ℕ) :
    IsZero ((coverComplex family).homology (i + 1)) := by
  let hE : JointlyReflectIsomorphisms (fun V : Cᵒᵖ ↦
      (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj V ⋙
        AddCommGrpCat.uliftFunctor.{w, max u v}) :=
    { isIso η hη := by
        letI (V : Cᵒᵖ) : IsIso (η.app V) := by
          letI : IsIso (AddCommGrpCat.uliftFunctor.{w, max u v}.map (η.app V)) := hη V
          exact isIso_of_reflects_iso (η.app V) AddCommGrpCat.uliftFunctor
        exact NatIso.isIso_of_isIso_app η }
  apply HomologicalComplex.ExactAt.isZero_homology
  apply (hE.exactAt_iff (coverComplex family) (i + 1)).2
  intro V
  change (FiberDecomposition.raisedEvaluation family V.unop).ExactAt (i + 1)
  rw [FiberDecomposition.raisedEvaluation_eq]
  exact FiberDecomposition.original_exactAt_succ family V.unop i

/-- Positive-degree form of the fixed-target Cech homology vanishing theorem. -/
theorem coverComplex_homology_isZero_of_pos (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [Limits.HasCoproducts (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    (i : ℕ) (hi : 0 < i) :
    IsZero ((coverComplex family).homology i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact coverComplex_homology_isZero_succ family j

/-- Injective presheaf coefficients turn the positive exactness of the actual free-abelian
cover complex into positive Čech exactness. No covering hypothesis is needed. -/
theorem cochain_exactAt_succ_of_injective (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective F] (n : ℕ) :
    ((cochainFunctor family).obj F).ExactAt (n + 1) := by
  letI := (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj F).mp
    (inferInstance : Injective F)
  letI := Functor.preservesHomology_of_preservesEpis_and_kernels (preadditiveYoneda.obj F)
  have h : (coverComplex family).ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (coverComplex_homology_isZero_succ family n)
  have h' : (((preadditiveYoneda.obj F).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (coverComplex family).op).ExactAt (n + 1) := h.op.map (preadditiveYoneda.obj F)
  exact h'.of_iso (comparisonAppIso family F)

/-- Positive Čech cohomology of an injective presheaf vanishes. -/
theorem cochain_homology_isZero_succ_of_injective (family : ι → Over U)
    [HasIteratedFiberProducts family]
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})]
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective F] (n : ℕ) :
    IsZero (((cochainFunctor family).obj F).homology (n + 1)) :=
  (cochain_exactAt_succ_of_injective family F n).isZero_homology

end CategoryTheory.Cech.FreeAbelian
