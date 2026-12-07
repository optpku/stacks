module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Free-abelian Čech cover complexes

This module owns the Čech simplicial formal coproduct built from the iterated fibre products of a
fixed-target family.  It keeps the product hypothesis local to that family, then applies the
free-abelian Yoneda functor to obtain the chain complex used to resolve a Čech cover.
-/

@[expose] public section

noncomputable section

universe z w u v

namespace CategoryTheory

open Limits Opposite AlgebraicTopology

/-- Products of constant copies of ℤ detect the size of the indexing universe. This derives
the bound needed for coproducts from the product hypothesis already in the Čech API. -/
theorem univLE_of_hasProducts_addCommGrp [HasProducts.{w} AddCommGrpCat.{z}] :
    UnivLE.{w, z} := by
  classical
  constructor
  intro I
  let Z : AddCommGrpCat.{z} := AddCommGrpCat.of (ULift.{z} ℤ)
  let e : I → (Z ⟶ ∏ᶜ fun _ : I ↦ Z) :=
    fun i ↦ Pi.lift (fun j ↦ if j = i then 𝟙 Z else 0)
  refine small_of_injective (f := e) ?_
  intro i j hij
  by_contra hne
  have h := congrArg (fun f ↦ f ≫ Pi.π (fun _ : I ↦ Z) i) hij
  have hz : (𝟙 Z : Z ⟶ Z) = 0 := by
    simpa only [e, Pi.lift_π, if_pos rfl, if_neg hne, if_true] using h
  have h1 := congrArg ULift.down (ConcreteCategory.congr_hom hz (ULift.up (1 : ℤ)))
  exact one_ne_zero h1

/-- A fixed-target family has all finite iterated fibre products needed for its Čech nerve. -/
@[stacks 03AS "iterated fibre products for a fixed-target family"]
class HasIteratedFiberProducts {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) : Prop where
  hasProduct : ∀ p : ℕ, ∀ f : Fin (p + 1) → ι, HasProduct (family ∘ f)

/-- Finite products in the slice provide the iterated fibre products of every fixed-target family.
-/
@[stacks 03AS "finite-product instance for iterated fibre products"]
instance hasIteratedFiberProducts_of_hasFiniteProducts {C : Type u} [Category.{v} C] {U : C}
    {ι : Type w} (family : ι → Over U) [HasFiniteProducts (Over U)] :
    HasIteratedFiberProducts family where
  hasProduct := fun _ _ => inferInstance

/-- The selected product of a tuple in a family with iterated fibre products. -/
@[stacks 03AS "selected family product"]
abbrev familyHasProduct {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ)
    (f : Fin (p + 1) → ι) : HasProduct (family ∘ f) :=
  HasIteratedFiberProducts.hasProduct p f

/-- The degree-`p` formal coproduct of iterated fibre products of a fixed-target family. -/
@[stacks 03AS "degreewise family power"]
noncomputable def familyPower {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ) :
    FormalCoproduct.{w} (Over U) where
  I := Fin (p + 1) → ι
  obj f :=
    -- Pin the selected family product; an ambient finite-product instance may be a different
    -- non-definitional choice.
    -- Local instance justification (defeq pin): selected source product for `familyPower`.
    letI := familyHasProduct family p f
    ∏ᶜ (family ∘ f)

/-- The projection from a degree-`p` family power to its `a`-th member of the original family. -/
@[stacks 03AS "family power projection"]
noncomputable def familyPowerProjection {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ) (a : Fin (p + 1)) :
    familyPower family p ⟶ FormalCoproduct.mk ι family where
  f i := i a
  φ i :=
    -- Reuse the product witness selected by `familyPower`; changing it here would change the
    -- source object definitionally and would no longer describe its canonical projection.
    -- Local instance justification (defeq pin): selected source product for the projection.
    letI := familyHasProduct family p i
    Pi.π (family ∘ i) a

/-- Reindex an iterated-fibre-product formal coproduct along a map of finite index tuples. -/
@[stacks 03AS "family power reindexing"]
noncomputable def familyMapPower {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1)) :
    familyPower family q ⟶ familyPower family p where
  f i := i ∘ g
  φ i :=
    -- Both witnesses must agree with the source and target objects selected by `familyPower`.
    -- Local instance justification (defeq pin): selected source product for the reindexing map.
    letI := familyHasProduct family q i
    -- Local instance justification (defeq pin): selected target product for the reindexing map.
    letI := familyHasProduct family p (i ∘ g)
    Pi.lift (fun a ↦ Pi.π (family ∘ i) (g a))

/-- Reindexing an iterated-fibre-product formal coproduct along an identity map is the identity.
-/
theorem familyMapPower_id {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ) :
    familyMapPower family (id : Fin (p + 1) → Fin (p + 1)) = 𝟙 (familyPower family p) := by
  refine FormalCoproduct.hom_ext ?_ ?_
  · rfl
  intro i
  letI := familyHasProduct family p i
  change Pi.lift (f := family ∘ i) (fun a ↦ Pi.π (family ∘ i) a) ≫ 𝟙 _ = 𝟙 _
  apply Pi.hom_ext
  intro a
  simp only [Category.comp_id, Category.id_comp, Pi.lift_π]

/-- Reindexing an iterated-fibre-product formal coproduct reverses composition of index maps. -/
theorem familyMapPower_comp {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] {p q r : ℕ}
    (first : Fin (p + 1) → Fin (q + 1)) (second : Fin (q + 1) → Fin (r + 1)) :
    familyMapPower family (second ∘ first) =
      familyMapPower family second ≫ familyMapPower family first := by
  refine FormalCoproduct.hom_ext ?_ ?_
  · rfl
  intro i
  letI := familyHasProduct family r i
  letI := familyHasProduct family q (i ∘ second)
  letI := familyHasProduct family p (i ∘ second ∘ first)
  change Pi.lift (f := family ∘ (i ∘ second ∘ first))
    (fun a ↦ Pi.π (family ∘ i) (second (first a))) ≫ 𝟙 _ =
    Pi.lift (f := family ∘ (i ∘ second)) (fun a ↦ Pi.π (family ∘ i) (second a)) ≫
      Pi.lift (f := family ∘ (i ∘ second ∘ first))
        (fun a ↦ Pi.π (family ∘ (i ∘ second)) (first a))
  apply Pi.hom_ext
  intro a
  simp only [Category.comp_id, Category.assoc, Pi.lift_π]
  exact (Pi.lift_π (f := family ∘ (i ∘ second))
    (fun a ↦ Pi.π (family ∘ i) (second a)) (first a)).symm

/-- The Čech simplicial formal coproduct of a fixed-target family, constructed from its iterated
fibre products. -/
@[stacks 03AS "family Cech simplicial object"]
noncomputable def familyCech {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] :
    SimplicialObject (FormalCoproduct.{w} (Over U)) where
  obj n := familyPower family n.unop.len
  map f := familyMapPower family f.unop.toOrderHom
  map_id := fun n => familyMapPower_id family n.unop.len
  map_comp := fun f g => familyMapPower_comp family g.unop.toOrderHom f.unop.toOrderHom

/-- With finite products in the slice, the selected nerve is the usual formal-coproduct
Čech nerve. Product witnesses are propositions, so this identification does not choose
any new intersection objects. -/
theorem familyCech_eq_cech {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasFiniteProducts (Over U)]
    [HasIteratedFiberProducts family] :
    familyCech family = (FormalCoproduct.mk ι family).cech := by
  rfl

/-- The degree of `familyCech` is the corresponding formal coproduct of iterated fibre products.
-/
@[simp]
theorem familyCech_obj {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (n : SimplexCategoryᵒᵖ) :
    (familyCech family).obj n = familyPower family n.unop.len := rfl

/-- The `j`-th face of `familyCech` is the reindexing morphism induced by the standard simplex
face injection. -/
@[simp]
theorem familyCech_face {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (n : ℕ) (j : Fin (n + 2)) :
    SimplicialObject.δ (familyCech family) j =
      familyMapPower family (SimplexCategory.δ j).toOrderHom := rfl

/-- The chain complex of additive presheaves obtained from the free-abelian Čech simplicial
formal coproduct of a fixed-target family. -/
/- This is the slice-valued presentation used by the sectionwise companion below. -/
abbrev freeAbelianCechChainComplex {C : Type u} [Category.{v} C] {U : C}
    [HasCoproducts ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})] [HasProducts AddCommGrpCat.{v}]
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family] :
    ChainComplex ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v}) ℕ :=
  (alternatingFaceMapComplex ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})).obj
    (familyCech family ⋙
      (FormalCoproduct.eval.{w} (Over U) ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})).obj
        FreeAbelianYoneda.functor)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sections of a selected family product are tuples of sections of the family.
The equivalence is explicit and uses only the products selected for this family. -/
noncomputable def familyPowerSectionsEquiv {C : Type u} [Category.{v} C] {U : C}
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    (V : Over U) (n : ℕ) :
    (Σ i : (familyPower family n).I, V ⟶ (familyPower family n).obj i) ≃
      (Fin (n + 1) → Σ i : ι, V ⟶ family i) where
  toFun t a :=
    letI := familyHasProduct family n t.1
    ⟨t.1 a, t.2 ≫ Pi.π (family ∘ t.1) a⟩
  invFun t :=
    letI := familyHasProduct family n (fun a ↦ (t a).1)
    ⟨fun a ↦ (t a).1, Pi.lift (fun a ↦ (t a).2)⟩
  left_inv t := by
    rcases t with ⟨i, f⟩
    letI := familyHasProduct family n i
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Pi.hom_ext
    intro a
    simp only [Pi.lift_π]
  right_inv t := by
    funext a
    letI := familyHasProduct family n (fun a ↦ (t a).1)
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    simp only [Pi.lift_π]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reindexing intersections becomes reindexing tuples under the section equivalence.
This applies in particular to every face map of the Čech complex. -/
theorem familyPowerSectionsEquiv_reindex {C : Type u} [Category.{v} C] {U : C}
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    (V : Over U) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (t : Σ i : (familyPower family q).I, V ⟶ (familyPower family q).obj i) :
    familyPowerSectionsEquiv family V p
        ⟨(familyMapPower family g).f t.1, t.2 ≫ (familyMapPower family g).φ t.1⟩ =
      (familyPowerSectionsEquiv family V q t) ∘ g := by
  rcases t with ⟨i, f⟩
  letI := familyHasProduct family q i
  letI := familyHasProduct family p (i ∘ g)
  funext a
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  change (f ≫ Pi.lift (f := family ∘ (i ∘ g)) (fun a ↦ Pi.π (family ∘ i) (g a))) ≫
    Pi.π (family ∘ (i ∘ g)) a = f ≫ Pi.π (family ∘ i) (g a)
  rw [Category.assoc, Pi.lift_π]

namespace Cech.FreeAbelian.SliceContraction
variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasCoproducts ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})] [HasProducts AddCommGrpCat.{v}]

/-- The free abelian representable for a selected intersection in the slice. -/
abbrev summand (n : ℕ) (t : Fin (n + 1) → ι) :=
  FreeAbelianYoneda.obj ((familyPower family n).obj t)

/-- A degree of the free abelian Čech complex evaluated at a slice object. -/
abbrev X (V : Over U) (n : ℕ) : AddCommGrpCat.{v} :=
  ((freeAbelianCechChainComplex family).X n).obj (op V)

/-- The evaluated canonical coproduct inclusion of a representable summand. -/
def inclusion (V : Over U) (n : ℕ) (t : Fin (n + 1) → ι) :
    (summand family n t).obj (op V) ⟶ X family V n :=
  (Sigma.ι (summand family n) t).app (op V)

/-- The coproduct cofan after evaluation, with the existing Čech degree as its vertex. -/
def cofan (V : Over U) (n : ℕ) :
    Cofan (fun t : Fin (n + 1) → ι ↦ (summand family n t).obj (op V)) :=
  Cofan.mk (X family V n) (inclusion family V n)

/-- Evaluation preserves this coproduct via its explicit product right adjoint. -/
def isColimit (V : Over U) (n : ℕ) : IsColimit (cofan family V n) :=
  (Cofan.isColimitMapCoconeEquiv ((evaluation _ _).obj (op V)) (summand family n)
    (Cofan.mk _ (Sigma.ι (summand family n))))
    (isColimitOfPreserves ((evaluation _ _).obj (op V))
      (coproductIsCoproduct (summand family n)))

/-- The generator indexed by an intersection and an arrow into it. -/
def generator (V : Over U) (n : ℕ) (t : Fin (n + 1) → ι)
    (f : V ⟶ (familyPower family n).obj t) : X family V n :=
  inclusion family V n t (FreeAbelianGroup.of f)

/-- Morphisms out of a Čech degree are determined by its free generators. -/
theorem hom_ext (V : Over U) (n : ℕ) {A : AddCommGrpCat.{v}}
    (a b : X family V n ⟶ A)
    (h : ∀ t f, a (generator family V n t f) = b (generator family V n t f)) : a = b := by
  apply Cofan.IsColimit.hom_ext (isColimit family V n)
  intro t
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift_ext
  exact h t

/-- The evaluated reindexing map between Čech degrees. -/
abbrev mapPower (V : Over U) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    X family V q ⟶ X family V p :=
  (((FormalCoproduct.eval.{w} (Over U) ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})).obj
    FreeAbelianYoneda.functor).map (familyMapPower family g)).app (op V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reindexing carries a summand by its canonical product projection. -/
theorem inclusion_mapPower (V : Over U) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1)) (t : Fin (q + 1) → ι) :
    inclusion family V q t ≫ mapPower family V g =
      (FreeAbelianYoneda.map ((familyMapPower family g).φ t)).app (op V) ≫
        inclusion family V p (t ∘ g) := by
  change ((Sigma.ι (summand family q) t) ≫ Sigma.desc _).app (op V) = _
  rw [Sigma.ι_desc]
  rfl

/-- Reindexing a free generator composes its arrow with the selected product map. -/
@[simp] theorem mapPower_generator (V : Over U) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1)) (t : Fin (q + 1) → ι)
    (f : V ⟶ (familyPower family q).obj t) :
    mapPower family V g (generator family V q t f) =
      generator family V p (t ∘ g) (f ≫ (familyMapPower family g).φ t) := by
  have h := ConcreteCategory.congr_hom (inclusion_mapPower family V g t)
    (FreeAbelianGroup.of f)
  exact h


/-- A lift of the fixed slice object to one member of the family. -/
abbrev Lift (V : Over U) := Σ i : ι, V ⟶ family i

/-- A tuple of lifts gives a generator via the universal map to their selected product. -/
def tupleGenerator (V : Over U) (n : ℕ) (r : Fin (n + 1) → Lift family V) : X family V n :=
  letI := familyHasProduct family n (fun a ↦ (r a).1)
  generator family V n (fun a ↦ (r a).1) (Pi.lift (fun a ↦ (r a).2))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tuples of lifts generate each evaluated Čech degree. -/
theorem hom_ext_tuple (V : Over U) (n : ℕ) {A : AddCommGrpCat.{v}}
    (a b : X family V n ⟶ A)
    (h : ∀ r, a (tupleGenerator family V n r) = b (tupleGenerator family V n r)) : a = b := by
  apply hom_ext family V n a b
  intro t f
  letI := familyHasProduct family n t
  have hf : Pi.lift (f := family ∘ t) (fun a ↦ f ≫ Pi.π (family ∘ t) a) = f := by
    apply Pi.hom_ext
    intro a
    simp only [Pi.lift_π]
  simpa only [tupleGenerator, hf] using h (fun a ↦ ⟨t a, f ≫ Pi.π (family ∘ t) a⟩)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On tuples of lifts, reindexing is precomposition of the tuple. -/
@[simp] theorem mapPower_tupleGenerator (V : Over U) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1)) (r : Fin (q + 1) → Lift family V) :
    mapPower family V g (tupleGenerator family V q r) =
      tupleGenerator family V p (r ∘ g) := by
  letI := familyHasProduct family q (fun a ↦ (r a).1)
  letI := familyHasProduct family p ((fun a ↦ (r a).1) ∘ g)
  dsimp only [tupleGenerator]
  rw [mapPower_generator]
  congr 1
  apply Pi.hom_ext
  intro a
  simp [familyMapPower, Category.assoc]
  exact (Pi.lift_π (f := family ∘ ((fun a ↦ (r a).1) ∘ g))
    (fun a ↦ (r (g a)).2) a).symm

/-- Insert a supplied lift in the first coordinate, using the free and coproduct universal
properties. This definition selects no lift. -/
def contraction (V : Over U) (s : Lift family V) (n : ℕ) :
    X family V n ⟶ X family V (n + 1) :=
  Cofan.IsColimit.desc (isColimit family V n) (fun t ↦
    letI := familyHasProduct family n t
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun f : V ⟶ (familyPower family n).obj t ↦
      tupleGenerator family V (n + 1)
        (Fin.cases s (fun a ↦ ⟨t a, f ≫ Pi.π (family ∘ t) a⟩)))))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The contraction inserts its supplied lift before the projections of a generator. -/
@[simp] theorem contraction_generator (V : Over U) (s : Lift family V) (n : ℕ)
    (t : Fin (n + 1) → ι) (f : V ⟶ (familyPower family n).obj t) :
    contraction family V s n (generator family V n t f) =
      tupleGenerator family V (n + 1)
        (Fin.cases s (fun a ↦ ⟨t a, f ≫ (familyPowerProjection family n a).φ t⟩)) := by
  have h := Cofan.IsColimit.fac (isColimit family V n) (fun t ↦
    letI := familyHasProduct family n t
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun f : V ⟶ (familyPower family n).obj t ↦
      tupleGenerator family V (n + 1)
        (Fin.cases s (fun a ↦ ⟨t a, f ≫ Pi.π (family ∘ t) a⟩))))) t
  letI := familyHasProduct family n t
  have h' := ConcreteCategory.congr_hom h (FreeAbelianGroup.of f)
  change _ = FreeAbelianGroup.lift (fun g : V ⟶ (familyPower family n).obj t ↦
    tupleGenerator family V (n + 1)
      (Fin.cases s (fun a ↦ ⟨t a, g ≫ Pi.π (family ∘ t) a⟩))) (FreeAbelianGroup.of f) at h'
  rw [FreeAbelianGroup.lift_apply_of] at h'
  exact h'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The contraction acts on tuples by insertion in the first coordinate. -/
@[simp] theorem contraction_tupleGenerator (V : Over U) (s : Lift family V) (n : ℕ)
    (r : Fin (n + 1) → Lift family V) :
    contraction family V s n (tupleGenerator family V n r) =
      tupleGenerator family V (n + 1) (Fin.cases s r) := by
  letI := familyHasProduct family n (fun a ↦ (r a).1)
  change contraction family V s n
    (generator family V n (fun a ↦ (r a).1) (Pi.lift (fun a ↦ (r a).2))) = _
  rw [contraction_generator]
  congr 1
  funext a
  cases a using Fin.cases with
  | zero => rfl
  | succ a =>
    dsimp [familyPowerProjection]
    rw [Pi.lift_π]

/-- A face of the evaluated Čech simplicial abelian group. -/
abbrev face (V : Over U) (n : ℕ) (j : Fin (n + 2)) :=
  mapPower family V (SimplexCategory.δ j).toOrderHom

/-- Deleting the inserted first coordinate is the identity. -/
theorem contraction_face_zero (V : Over U) (s : Lift family V) (n : ℕ) :
    contraction family V s n ≫ face family V n 0 = 𝟙 _ := by
  apply hom_ext_tuple family V n
  intro r
  simp only [ConcreteCategory.comp_apply, contraction_tupleGenerator, mapPower_tupleGenerator,
    ConcreteCategory.id_apply]
  congr 1

/-- Deleting a later coordinate commutes with insertion of the supplied lift. -/
theorem contraction_face_succ (V : Over U) (s : Lift family V) (n : ℕ)
    (j : Fin (n + 2)) :
    contraction family V s (n + 1) ≫ face family V (n + 1) j.succ =
      face family V n j ≫ contraction family V s n := by
  apply hom_ext_tuple family V (n + 1)
  intro r
  simp only [ConcreteCategory.comp_apply, contraction_tupleGenerator, mapPower_tupleGenerator]
  congr 1
  funext a
  cases a using Fin.cases <;> simp [SimplexCategory.δ]



/-- The simplicial abelian group obtained by evaluating the free abelian Čech object. -/
abbrev simplicial (V : Over U) : SimplicialObject AddCommGrpCat.{v} :=
  familyCech family ⋙
    (FormalCoproduct.eval.{w} (Over U) ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})).obj
      FreeAbelianYoneda.functor ⋙ (evaluation _ _).obj (op V)

/-- The free abelian group on a point in the coefficient universe, a model of the integers. -/
abbrev augmentationTarget : AddCommGrpCat.{v} := AddCommGrpCat.free.obj PUnit

/-- Send each intersection generator to the generator of the point. This need not be surjective
when the object has no lift to any member. -/
def augmentation (V : Over U) (n : ℕ) : X family V n ⟶ augmentationTarget.{v} :=
  Cofan.IsColimit.desc (isColimit family V n) (fun _ ↦
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun _ ↦ FreeAbelianGroup.of PUnit.unit)))

/-- The augmentation has coefficient one on each generator. -/
@[simp] theorem augmentation_generator (V : Over U) (n : ℕ)
    (t : Fin (n + 1) → ι) (f : V ⟶ (familyPower family n).obj t) :
    augmentation family V n (generator family V n t f) = FreeAbelianGroup.of PUnit.unit := by
  exact ConcreteCategory.congr_hom
    (Cofan.IsColimit.fac (isColimit family V n) (fun _ ↦
      AddCommGrpCat.ofHom (FreeAbelianGroup.lift (fun _ ↦ FreeAbelianGroup.of PUnit.unit))) t)
    (FreeAbelianGroup.of f)

/-- The augmentation has coefficient one on every tuple of lifts. -/
@[simp] theorem augmentation_tupleGenerator (V : Over U) (n : ℕ)
    (r : Fin (n + 1) → Lift family V) :
    augmentation family V n (tupleGenerator family V n r) = FreeAbelianGroup.of PUnit.unit :=
  augmentation_generator family V n _ _

/-- The actual augmentation of the evaluated Čech simplicial abelian group. -/
def augmented (V : Over U) : SimplicialObject.Augmented AddCommGrpCat.{v} where
  left := simplicial family V
  right := augmentationTarget.{v}
  hom :=
    { app a := augmentation family V a.unop.len
      naturality := by
        intro a b f
        apply hom_ext_tuple family V a.unop.len
        intro r
        change augmentation family V b.unop.len
            (mapPower family V f.unop.toOrderHom (tupleGenerator family V a.unop.len r)) =
          augmentation family V a.unop.len (tupleGenerator family V a.unop.len r)
        rw [mapPower_tupleGenerator, augmentation_tupleGenerator, augmentation_tupleGenerator] }

/-- The section of the augmentation induced by a supplied lift. -/
def augmentationSection (V : Over U) (s : Lift family V) :
    augmentationTarget.{v} ⟶ X family V 0 :=
  AddCommGrpCat.ofHom (FreeAbelianGroup.lift
    (fun _ ↦ tupleGenerator family V 0 (fun _ ↦ s)))

/-- The section sends the point generator to the supplied lift in degree zero. -/
@[simp] theorem augmentationSection_generator (V : Over U) (s : Lift family V) :
    augmentationSection family V s (FreeAbelianGroup.of PUnit.unit) =
      tupleGenerator family V 0 (fun _ ↦ s) := FreeAbelianGroup.lift_apply_of _ _

/-- Insertion contracts the augmented evaluated Čech object, with augmentation, face, and
degeneracy compatibility. -/
def extraDegeneracy (V : Over U) (s : Lift family V) :
    (augmented family V).ExtraDegeneracy where
  s' := augmentationSection family V s
  s n := contraction family V s n
  s'_comp_ε := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro a
    cases a
    change augmentation family V 0
      (augmentationSection family V s (FreeAbelianGroup.of PUnit.unit)) = _
    rw [augmentationSection_generator, augmentation_tupleGenerator]
    rfl
  s₀_comp_δ₁ := by
    apply hom_ext_tuple family V 0
    intro r
    change face family V 0 1 (contraction family V s 0 (tupleGenerator family V 0 r)) =
      augmentationSection family V s (augmentation family V 0 (tupleGenerator family V 0 r))
    rw [contraction_tupleGenerator, mapPower_tupleGenerator, augmentation_tupleGenerator,
      augmentationSection_generator]
    congr 1
    funext a
    have ha : a = 0 := Fin.eq_zero a
    subst a
    rfl
  s_comp_δ₀ := contraction_face_zero family V s
  s_comp_δ := contraction_face_succ family V s
  s_comp_σ := by
    intro n j
    apply hom_ext_tuple family V n
    intro r
    change mapPower family V (SimplexCategory.σ j.succ).toOrderHom
        (contraction family V s n (tupleGenerator family V n r)) =
      contraction family V s (n + 1)
        (mapPower family V (SimplexCategory.σ j).toOrderHom (tupleGenerator family V n r))
    rw [contraction_tupleGenerator, mapPower_tupleGenerator, mapPower_tupleGenerator,
      contraction_tupleGenerator]
    congr 1
    funext a
    cases a using Fin.cases <;> simp [SimplexCategory.σ]


/-- Evaluation of the existing presheaf chain complex. -/
abbrev evaluatedChain (V : Over U) :=
  (((evaluation (Over U)ᵒᵖ AddCommGrpCat.{v}).obj (op V)).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (freeAbelianCechChainComplex family)

/-- Evaluation commutes with the alternating-face construction. -/
theorem evaluatedChain_eq (V : Over U) : evaluatedChain family V =
    (alternatingFaceMapComplex AddCommGrpCat.{v}).obj (simplicial family V) := by
  change ((alternatingFaceMapComplex ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v}) ⋙
    ((evaluation _ _).obj (op V)).mapHomologicalComplex (ComplexShape.down ℕ)).obj _) = _
  rw [map_alternatingFaceMapComplex]
  rfl

/-- With no lift to any member, every evaluated degree is zero, including degree zero. -/
theorem isZero_of_no_lift (V : Over U) (h : IsEmpty (Lift family V)) (n : ℕ) :
    IsZero (X family V n) := by
  rw [IsZero.iff_id_eq_zero]
  apply hom_ext_tuple family V n
  intro r
  exact (h.false (r 0)).elim

/-- Positive exactness follows from the extra degeneracy, or from the zero complex if there are no
lifts. No covering hypothesis is needed. -/
theorem exactAt_succ (V : Over U) (n : ℕ) :
    (evaluatedChain family V).ExactAt (n + 1) := by
  classical
  by_cases h : Nonempty (Lift family V)
  · obtain ⟨s⟩ := h
    rw [evaluatedChain_eq, HomologicalComplex.exactAt_iff_isZero_homology]
    exact (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
      augmentationTarget.{v} (n + 1) (Nat.succ_ne_zero n)).of_iso
        ((extraDegeneracy family V s).homotopyEquiv.toHomologyIso (n + 1))
  · haveI : IsEmpty (Lift family V) := not_nonempty_iff.mp h
    exact HomologicalComplex.ExactAt.of_isZero (isZero_of_no_lift family V inferInstance (n + 1))

end Cech.FreeAbelian.SliceContraction

namespace Cech.FreeAbelian.SliceContraction
universe a
/-- Tuples in a set, with reindexing along simplex maps. -/
def tuples (S : Type a) : SimplicialObject (Type a) where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun t ↦ t ∘ f.unop.toOrderHom

/-- The usual augmentation of tuples to a point. -/
def tupleAugmented (S : Type a) : SimplicialObject.Augmented (Type a) :=
  Comma.mk (tuples S) PUnit.{a + 1}
    { app _ := ↾fun _ ↦ PUnit.unit }

/-- The standard contraction inserts a supplied element into the first coordinate. -/
def tupleExtraDegeneracy {S : Type a} (s : S) :
    SimplicialObject.Augmented.ExtraDegeneracy (tupleAugmented S) where
  s' := ↾fun _ _ ↦ s
  s n := ↾fun t ↦ Fin.cons s t
  s'_comp_ε := by
    ext x
    change (PUnit.unit : PUnit.{a + 1}) = x
    exact Subsingleton.elim _ _
  s₀_comp_δ₁ := by
    ext t
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  s_comp_δ₀ n := by
    ext t
    funext j
    rfl
  s_comp_δ n i := by
    ext t
    funext j
    cases j using Fin.cases <;>
      simp [tupleAugmented, tuples, SimplicialObject.δ, SimplexCategory.δ, Function.comp_def]
  s_comp_σ n i := by
    ext t
    funext j
    cases j using Fin.cases <;>
      simp [tupleAugmented, tuples, SimplicialObject.σ, SimplexCategory.σ, Function.comp_def]

/-- The free-abelian chain complex on tuples, in any coefficient universe. -/
abbrev tupleComplex (S : Type a) : ChainComplex AddCommGrpCat.{a} ℕ :=
  (alternatingFaceMapComplex AddCommGrpCat).obj (tuples S ⋙ AddCommGrpCat.free)

/-- An empty set of lifts gives zero in every degree, including degree zero. -/
theorem tupleComplex_X_isZero_of_isEmpty (S : Type a) [IsEmpty S] (n : ℕ) :
    IsZero ((tupleComplex S).X n) := by
  change IsZero (AddCommGrpCat.of (FreeAbelianGroup (Fin (n + 1) → S)))
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Insert a supplied first coordinate in a nonempty fibre; an empty fibre is already zero. -/
theorem tupleComplex_exactAt_succ (S : Type a) (i : ℕ) :
    (tupleComplex S).ExactAt (i + 1) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h =>
    letI := h
    exact HomologicalComplex.ExactAt.of_isZero
      (tupleComplex_X_isZero_of_isEmpty S (i + 1))
  | inr h =>
    obtain ⟨s⟩ := h
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
        (AddCommGrpCat.free.obj PUnit.{a + 1}) (i + 1) (Nat.succ_ne_zero i))
      (((tupleExtraDegeneracy s).map AddCommGrpCat.free).homotopyEquiv.toHomologyIso (i + 1))
end Cech.FreeAbelian.SliceContraction

/-- The free-abelian Čech chain complex on the slice has zero homology in degree `i + 1`. -/
theorem freeAbelianCechCoverChainComplex_homology_isZero_succ
    {C : Type u} [Category.{v} C] {U : C} {ι : Type w} (family : ι → Over U)
    [HasIteratedFiberProducts family] [HasCoproducts ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})]
    [HasProducts AddCommGrpCat.{v}] (i : ℕ) :
    IsZero ((freeAbelianCechChainComplex family).homology (i + 1)) := by
  let hE : JointlyReflectIsomorphisms (fun V : (Over U)ᵒᵖ ↦
      (evaluation (Over U)ᵒᵖ AddCommGrpCat.{v}).obj V) :=
    { isIso φ hφ := by
        letI : ∀ V : (Over U)ᵒᵖ, IsIso (φ.app V) := fun V ↦ hφ V
        exact NatIso.isIso_of_isIso_app φ }
  apply HomologicalComplex.ExactAt.isZero_homology
  exact (hE.exactAt_iff (freeAbelianCechChainComplex family) (i + 1)).2
    (fun V ↦ Cech.FreeAbelian.SliceContraction.exactAt_succ family V.unop i)

/-- The free-abelian Čech chain complex on the slice has zero homology in every positive degree. -/
theorem freeAbelianCechCoverChainComplex_homology_isZero_of_pos {C : Type u} [Category.{v} C]
    {U : C} {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasCoproducts ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{v})] [HasProducts AddCommGrpCat.{v}]
    (i : ℕ) (hi : 0 < i) :
    IsZero ((freeAbelianCechChainComplex family).homology i) := by
  cases i with
  | zero => exact (Nat.lt_irrefl 0 hi).elim
  | succ i => exact freeAbelianCechCoverChainComplex_homology_isZero_succ family i

end CategoryTheory
