module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTarget
public import ReasLib.CategoryTheory.Sites.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckUniverse
public import ReasLib.CategoryTheory.Sites.Cech.Coefficients

/-!
# Native module coefficients for finite fixed-target Čech covers

The site objects, arrows, rings and module carriers have independent universes.
Cofinality is tested on covering sieves, so no smallness of `C` or `Over U`
is imposed. Selected covers are indexed in `Type 0`; every finite family can
be reindexed there. The existing fixed-universe interfaces are unchanged.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf.Cech.FixedTarget

universe u v r m

namespace SheafOfModules.CofinalCech.Native

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Finite selected covers cofinal among all covering sieves. This avoids a
universe bound on the type of objects or on any slice category. -/
structure FiniteSieveSystem (J : GrothendieckTopology C) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{0} U)) : Prop where
  coversTop : ∀ ⦃U : C⦄ {cover : Cover.{0} U},
    cover ∈ Cov U → (J.over U).CoversTop cover.family
  target_mem : ∀ ⦃U : C⦄ {cover : Cover.{0} U}, cover ∈ Cov U → U ∈ B
  members_mem : ∀ ⦃U : C⦄ {cover : Cover.{0} U}, cover ∈ Cov U →
    ∀ i, (cover.family i).left ∈ B
  intersections_mem : ∀ ⦃U : C⦄ {cover : Cover.{0} U}, cover ∈ Cov U →
    ∀ n i, cover.intersection n i ∈ B
  finite : ∀ ⦃U : C⦄ {cover : Cover.{0} U}, cover ∈ Cov U →
    Finite cover.toFormalCoproduct.I
  cofinal : ∀ ⦃U : C⦄, U ∈ B → ∀ S : Sieve U, S ∈ J U →
    ∃ cover : Cover.{0} U, cover ∈ Cov U ∧ ∀ i, S (cover.family i).hom

namespace FiniteSieveSystem

/-- Every intersection index is finite; only finite products occur in the
selected complexes. -/
theorem finite_index {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) {U : C} {cover : Cover.{0} U}
    (hcover : cover ∈ Cov U) (n : ℕ) : Finite (cover.index n) := by
  letI := hCov.finite hcover
  change Finite (Fin (n + 1) → cover.toFormalCoproduct.I)
  infer_instance

/-- The underlying arrows of a selected family generate a covering sieve. -/
theorem coveringSieve_mem {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) {U : C} {cover : Cover.{0} U}
    (hcover : cover ∈ Cov U) :
    Sieve.ofArrows (fun i ↦ (cover.family i).left)
      (fun i ↦ (cover.family i).hom) ∈ J U := by
  have hc := ((J.over U).coversTop_iff_of_isTerminal _
    (Over.mkIdTerminal (X := U)) cover.family).mp (hCov.coversTop hcover)
  rw [← Sieve.ofArrows_eq_ofObjects (Over.mkIdTerminal (X := U)) cover.family
    (fun i ↦ Over.homMk (cover.family i).hom (Category.comp_id _))] at hc
  rwa [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at hc

/-- Finite sieve cofinality makes controlled objects quasi-compact without
requiring their slice categories to have small object types. -/
theorem quasiCompactObject {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) {U : C} (hU : U ∈ B) :
    J.QuasiCompactObject U := by
  intro S
  obtain ⟨cover, hcover, hmem⟩ := hCov.cofinal hU S.val S.condition
  letI := hCov.finite hcover
  let f : cover.toFormalCoproduct.I → S.Arrow :=
    fun i ↦ ⟨(cover.family i).left, (cover.family i).hom, hmem i⟩
  refine ⟨Set.range f, Set.finite_range f, ?_⟩
  apply J.superset_covering _ (hCov.coveringSieve_mem hcover)
  rintro V k ⟨Z, g, l, ⟨i⟩, rfl⟩
  exact ⟨_, g, _, ⟨(⟨f i, Set.mem_range_self i⟩ : Set.range f)⟩, rfl⟩

end FiniteSieveSystem

variable (R : Sheaf J RingCat.{r})

/-- The actual Čech complex, retaining the module carrier universe after
forgetting addition. No injectivity assertion about this forgetful functor is used. -/
abbrev cochainComplex {U : C} (cover : Cover.{0} U)
    (F : SheafOfModules.{m} R) : CochainComplex AddCommGrpCat.{m} ℕ :=
  (CategoryTheory.Cech.Coefficients.cochainFunctor.{m} cover.family).obj F.val.presheaf

/-- Native additive Čech cohomology. -/
abbrev cohomology {U : C} (cover : Cover.{0} U)
    (F : SheafOfModules.{m} R) (n : ℕ) : AddCommGrpCat.{m} :=
  (cochainComplex R cover F).homology n

section NativeRepresented

variable [UnivLE.{max v r, m}]

local instance : LocallySmall.{m} C :=
  ⟨fun X Y ↦ @Small.trans_univLE.{max v r, m, v} (X ⟶ Y)
    (small_max.{r} (X ⟶ Y)) inferInstance⟩

local instance (V : Cᵒᵖ) : Small.{m} (R.obj.obj V) :=
  @Small.trans_univLE.{max v r, m, r} (R.obj.obj V)
    (small_max.{v} (R.obj.obj V)) inferInstance

/-- Evaluation at the identity generator of the shrunk represented free module. -/
def homEquiv (X : C) (M : PresheafOfModules.{m} R.obj) :
    (PresheafOfModules.freeRepresentableOfUnivLE R.obj X ⟶ M) ≃ M.obj (op X) :=
  PresheafOfModules.freeRepresentableOfUnivLEEquiv R.obj

/-- The identity generator; its construction uses the explicit represented equivalence. -/
def unitSection (X : C) :
    (PresheafOfModules.freeRepresentableOfUnivLE.{u, v, r, m} R.obj X).obj (op X) :=
  homEquiv R X _ (𝟙 _)

/-- Covariance in the represented object, obtained by restricting the identity generator. -/
def freeRepresentableMap {X Y : C} (f : X ⟶ Y) :
    PresheafOfModules.freeRepresentableOfUnivLE.{u, v, r, m} R.obj X ⟶
      PresheafOfModules.freeRepresentableOfUnivLE R.obj Y :=
  (homEquiv R X _).symm
    ((PresheafOfModules.freeRepresentableOfUnivLE R.obj Y).map f.op (unitSection R Y))

/-- Naturality in the coefficient module is evaluation of the composite. -/
theorem homEquiv_comp {X : C} {M N : PresheafOfModules.{m} R.obj}
    (a : PresheafOfModules.freeRepresentableOfUnivLE R.obj X ⟶ M) (b : M ⟶ N) :
    homEquiv R X N (a ≫ b) = b.app (op X) (homEquiv R X M a) := rfl

/-- Naturality in the represented object follows from module-presheaf naturality. -/
theorem homEquiv_naturality {X Y : C} (f : X ⟶ Y)
    (M : PresheafOfModules.{m} R.obj)
    (a : PresheafOfModules.freeRepresentableOfUnivLE R.obj Y ⟶ M) :
    homEquiv R X M (freeRepresentableMap R f ≫ a) =
      M.map f.op (homEquiv R Y M a) := by
  rw [homEquiv_comp]
  unfold freeRepresentableMap
  rw [Equiv.apply_symm_apply]
  exact PresheafOfModules.naturality_apply a f.op (unitSection R Y)

set_option backward.isDefEq.respectTransparency false in
/-- The represented description agrees with the explicit postcomposition of basis arrows. -/
theorem freeRepresentableMap_eq {X Y : C} (f : X ⟶ Y) :
    freeRepresentableMap R f = PresheafOfModules.freeRepresentableOfUnivLEMap R.obj f := by
  apply (homEquiv R X _).injective
  unfold freeRepresentableMap
  rw [Equiv.apply_symm_apply]
  simp [homEquiv, unitSection, PresheafOfModules.freeRepresentableOfUnivLEEquiv,
    PresheafOfModules.freeRepresentableOfUnivLE,
    PresheafOfModules.freeRepresentableOfUnivLEMap, Finsupp.lmapDomain,
    Finsupp.mapDomain_single, shrinkYoneda, FunctorToTypes.shrink,
    FunctorToTypes.shrinkMap, shrinkYonedaObjObjEquiv]

/-- The shrunk represented free modules form a genuine functor, in the native universe. -/
def freeRepresentable : C ⥤ PresheafOfModules.{m} R.obj where
  obj X := PresheafOfModules.freeRepresentableOfUnivLE R.obj X
  map f := freeRepresentableMap R f
  map_id X := by
    apply (homEquiv R X _).injective
    unfold freeRepresentableMap
    rw [Equiv.apply_symm_apply, op_id, PresheafOfModules.map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply (homEquiv R X _).injective
    rw [homEquiv_naturality]
    unfold freeRepresentableMap
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, op_comp,
      PresheafOfModules.map_comp_apply]

/-- Additivity of the represented sections calculation. -/
def homAddEquiv (X : C) (M : PresheafOfModules.{m} R.obj) :
    ((freeRepresentable R).obj X ⟶ M) ≃+ M.obj (op X) where
  toEquiv := homEquiv R X M
  map_add' _ _ := rfl

/-- The native free covering chain uses the actual selected intersection objects. -/
abbrev coverComplex {U : C} (cover : Cover.{0} U) :
    ChainComplex (PresheafOfModules.{m} R.obj) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (familyCech cover.family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Hom from the native formal free module is the family of actual sections.
The inverse is coproduct descent of the explicit represented maps. -/
def formalHomSectionsEquiv (M : PresheafOfModules.{m} R.obj)
    (X : FormalCoproduct.{0} C) :
    (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).obj X ⟶ M) ≃ (∀ i, M.obj (op (X.obj i))) where
  toFun a i := homEquiv R (X.obj i) M (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ a)
  invFun s := Sigma.desc fun i ↦ (homEquiv R (X.obj i) M).symm (s i)
  left_inv a := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc, Equiv.symm_apply_apply]
  right_inv s := by
    funext i
    dsimp only
    rw [Sigma.ι_desc, Equiv.apply_symm_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The formal-family equivalence is additive, without increasing the section universe. -/
def formalHomSectionsAddEquiv (M : PresheafOfModules.{m} R.obj)
    (X : FormalCoproduct.{0} C) :
    (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).obj X ⟶ M) ≃+ (∀ i, M.obj (op (X.obj i))) where
  toEquiv := formalHomSectionsEquiv R M X
  map_add' a b := by
    funext i
    change homAddEquiv R (X.obj i) M (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ (a + b)) = _
    rw [Preadditive.comp_add, map_add]
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the coefficient presheaf, on every section of the formal family. -/
theorem formalHomSectionsEquiv_comp {M N : PresheafOfModules.{m} R.obj}
    (X : FormalCoproduct.{0} C)
    (a : ((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).obj X ⟶ M) (b : M ⟶ N) (i : X.I) :
    formalHomSectionsEquiv R N X (a ≫ b) i =
      b.app (op (X.obj i)) (formalHomSectionsEquiv R M X a i) := by
  change homEquiv R (X.obj i) N (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ (a ≫ b)) = _
  rw [← Category.assoc, homEquiv_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The formal-family sections calculation commutes with all formal-family maps. -/
theorem formalHomSectionsEquiv_naturality (M : PresheafOfModules.{m} R.obj)
    {X Y : FormalCoproduct.{0} C} (f : X ⟶ Y)
    (a : ((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).obj Y ⟶ M) (i : X.I) :
    formalHomSectionsEquiv R M X
        (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
          (freeRepresentable R)).map f ≫ a) i =
      M.map (f.φ i).op (formalHomSectionsEquiv R M Y a (f.f i)) := by
  change homEquiv R (X.obj i) M (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ _ ≫ a) = _
  rw [← Category.assoc, FormalCoproduct.eval_obj_map, Sigma.ι_desc, Category.assoc]
  exact homEquiv_naturality R (f.φ i) M _


namespace NativeContraction

open AlgebraicTopology

variable {U : C} (cover : Cover.{0} U) (V : C)

abbrev coeff := Shrink.{m} (R.obj.obj (op V))

abbrev summand (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index cover.family n) :=
  (freeRepresentable R).obj (CategoryTheory.Cech.FreeAbelian.intersection cover.family n i)

abbrev evalAdd := PresheafOfModules.toPresheaf.{m} R.obj ⋙
  (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{m}).obj (op V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
abbrev simplicial : SimplicialObject AddCommGrpCat.{m} :=
  familyCech cover.family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R) ⋙ evalAdd R V

abbrev X (n : ℕ) := (simplicial R cover V).obj (op (SimplexCategory.mk n))

def inclusion (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index cover.family n) :
    (evalAdd R V).obj (summand R cover n i) ⟶ X R cover V n :=
  (evalAdd R V).map (Sigma.ι (summand R cover n) i)

def cofan (n : ℕ) : Cofan (fun i : CategoryTheory.Cech.FreeAbelian.index cover.family n ↦
    (evalAdd R V).obj (summand R cover n i)) :=
  Cofan.mk (X R cover V n) (inclusion R cover V n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def isColimit (n : ℕ) : IsColimit (cofan R cover V n) :=
  (Cofan.isColimitMapCoconeEquiv (evalAdd R V) (summand R cover n)
    (Cofan.mk _ (Sigma.ι (summand R cover n))))
      (isColimitOfPreserves _ (coproductIsCoproduct (summand R cover n)))

def generator (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index cover.family n)
    (a : Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family n i)) (c : coeff R V) : X R cover V n :=
  inclusion R cover V n i (Finsupp.single a c)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem hom_ext (n : ℕ) {A : AddCommGrpCat.{m}} (f g : X R cover V n ⟶ A)
    (h : ∀ i a c, f (generator R cover V n i a c) =
      g (generator R cover V n i a c)) : f = g := by
  apply Cofan.IsColimit.hom_ext (isColimit R cover V n)
  intro i
  apply AddCommGrpCat.hom_ext
  change _ = (_ : (Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family n i) →₀ coeff R V) →+ A)
  apply Finsupp.addHom_ext
  intro a c
  exact h i a c

local instance (φ : V ⟶ U) : Small.{m} (Σ i : cover.toFormalCoproduct.I,
    Over.mk φ ⟶ cover.family i) :=
  @Small.trans_univLE.{max v r, m, v} _ (small_max.{r} _) inferInstance

abbrev Lift (φ : V ⟶ U) :=
  Shrink.{m} (Σ i : cover.toFormalCoproduct.I, Over.mk φ ⟶ cover.family i)

/-- This equivalence retains the actual composite to the fixed target. -/
def tupleEquiv (n : ℕ) :
    (Σ i : CategoryTheory.Cech.FreeAbelian.index cover.family n, Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family n i)) ≃
      (Σ φ : V ⟶ U, Fin (n + 1) → Lift cover V φ) :=
  (Equiv.sigmaCongrRight (fun _ ↦
    (equivShrink.{m} _).symm.trans Equiv.ulift.symm)).trans
    ((CategoryTheory.Cech.FreeAbelian.sectionFiberTupleEquiv cover.family V n).trans
      (Equiv.sigmaCongrRight (fun _ ↦ Equiv.piCongrRight
        (fun _ ↦ Equiv.ulift.trans (equivShrink.{m} _)))))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tupleEquiv_reindex {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (t : Σ i : CategoryTheory.Cech.FreeAbelian.index cover.family q, Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family q i)) :
    tupleEquiv cover V p
      ⟨(familyMapPower cover.family g).f t.1,
        equivShrink.{m} _ ((equivShrink.{m} _).symm t.2 ≫
          ((familyMapPower cover.family g).φ t.1).left)⟩ =
      let a := tupleEquiv cover V q t
      ⟨a.1, a.2 ∘ g⟩ := by
  let e := equivShrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection
    cover.family p ((familyMapPower cover.family g).f t.1))
  let z : V ⟶ CategoryTheory.Cech.FreeAbelian.intersection
      cover.family p ((familyMapPower cover.family g).f t.1) :=
    (equivShrink.{m}
      (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family q t.1)).symm t.2 ≫
        ((familyMapPower cover.family g).φ t.1).left
  have hi : e.symm (e z) = z := e.symm_apply_apply z
  let shrinkTuple (n : ℕ)
      (a : Σ φ : V ⟶ U, Fin (n + 1) →
        ULift.{u} (Σ i : cover.toFormalCoproduct.I, Over.mk φ ⟶ cover.family i)) :
      Σ φ : V ⟶ U, Fin (n + 1) → Lift cover V φ :=
    ⟨a.1, fun k ↦ equivShrink.{m} _ (a.2 k).down⟩
  have hstep := congrArg
    (fun b : V ⟶ CategoryTheory.Cech.FreeAbelian.intersection
        cover.family p ((familyMapPower cover.family g).f t.1) ↦
      shrinkTuple p ((CategoryTheory.Cech.FreeAbelian.sectionFiberTupleEquiv
        cover.family V p) ⟨(familyMapPower cover.family g).f t.1, ULift.up b⟩)) hi
  have hmain := congrArg (shrinkTuple p)
    (CategoryTheory.Cech.FreeAbelian.sectionFiberTupleEquiv_reindex cover.family V g
      ⟨t.1, ULift.up ((equivShrink.{m}
        (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family q t.1)).symm t.2)⟩)
  exact hstep.trans hmain

abbrev fiberSimplicial (φ : V ⟶ U) : SimplicialObject AddCommGrpCat.{m} :=
  CategoryTheory.Cech.FreeAbelian.SliceContraction.tuples (Lift cover V φ) ⋙
    PresheafOfModules.NativeFinsupp.functor (coeff R V)

abbrev fiberX (n : ℕ) (φ : V ⟶ U) :=
  (fiberSimplicial R cover V φ).obj (op (SimplexCategory.mk n))

local instance [Small.{m} (V ⟶ U)] :
    HasColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{m} :=
  hasColimitsOfShape_of_equivalence
    (Discrete.equivalence (equivShrink.{m} (V ⟶ U)).symm)

/-- The genuine fibers form a diagram of tuple complexes. -/
def diagram : SimplicialObject ((Discrete (V ⟶ U)) ⥤ AddCommGrpCat.{m}) where
  obj n := Discrete.functor (fun φ ↦ (fiberSimplicial R cover V φ).obj n)
  map f := Discrete.natTrans (fun φ ↦ (fiberSimplicial R cover V φ.as).map f)
  map_id n := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial R cover V φ.as).map_id n
  map_comp f g := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial R cover V φ.as).map_comp f g

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
abbrev totalSimplicial : SimplicialObject AddCommGrpCat.{m} :=
  diagram R cover V ⋙ colim

abbrev totalX (n : ℕ) := (totalSimplicial R cover V).obj (op (SimplexCategory.mk n))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def totalGenerator (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift cover V φ) (c : coeff R V) :
    totalX R cover V n := Sigma.ι (fiberX R cover V n) a.1 (Finsupp.single a.2 c)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def degreeHomComponent (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index cover.family n) :
    (evalAdd R V).obj (summand R cover n i) ⟶ totalX R cover V n :=
  AddCommGrpCat.ofHom (Finsupp.liftAddHom (fun a ↦
    ((Sigma.ι (fiberX R cover V n) (tupleEquiv cover V n ⟨i, a⟩).1).hom).comp
      (Finsupp.singleAddHom (tupleEquiv cover V n ⟨i, a⟩).2)))

def degreeHom (n : ℕ) : X R cover V n ⟶ totalX R cover V n :=
  Cofan.IsColimit.desc (isColimit R cover V n) (degreeHomComponent R cover V n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def degreeInvComponent (n : ℕ) (φ : V ⟶ U) :
    fiberX R cover V n φ ⟶ X R cover V n :=
  AddCommGrpCat.ofHom (Finsupp.liftAddHom (fun t ↦
    let a := (tupleEquiv cover V n).symm ⟨φ, t⟩
    ((inclusion R cover V n a.1).hom).comp (Finsupp.singleAddHom a.2)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def degreeInv (n : ℕ) : totalX R cover V n ⟶ X R cover V n :=
  Sigma.desc (degreeInvComponent R cover V n)

@[simp] theorem degreeHom_generator (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index cover.family n)
    (a : Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family n i)) (c : coeff R V) :
    degreeHom R cover V n (generator R cover V n i a c) =
      totalGenerator R cover V n (tupleEquiv cover V n ⟨i, a⟩) c := by
  have h := ConcreteCategory.congr_hom
    (Cofan.IsColimit.fac (isColimit R cover V n) (degreeHomComponent R cover V n) i)
      (Finsupp.single a c)
  calc
    _ = degreeHomComponent R cover V n i (Finsupp.single a c) := h
    _ = _ := by
      change (Finsupp.liftAddHom _) (Finsupp.single a c) = _
      exact PresheafOfModules.NativeFinsupp.lift_single (coeff R V) _ a c

@[simp] theorem degreeInv_totalGenerator (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift cover V φ) (c : coeff R V) :
    degreeInv R cover V n (totalGenerator R cover V n a c) =
      generator R cover V n ((tupleEquiv cover V n).symm a).1
        ((tupleEquiv cover V n).symm a).2 c := by
  have h := ConcreteCategory.congr_hom
    (Sigma.ι_desc (degreeInvComponent R cover V n) a.1) (Finsupp.single a.2 c)
  calc
    _ = degreeInvComponent R cover V n a.1 (Finsupp.single a.2 c) := h
    _ = _ := by
      change (Finsupp.liftAddHom _) (Finsupp.single a.2 c) = _
      exact PresheafOfModules.NativeFinsupp.lift_single (coeff R V) _ a.2 c

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Both directions use the actual tuple-of-lifts equivalence. -/
def degreeIso (n : ℕ) : X R cover V n ≅ totalX R cover V n where
  hom := degreeHom R cover V n
  inv := degreeInv R cover V n
  hom_inv_id := by
    apply hom_ext R cover V n
    intro i a c
    change degreeInv R cover V n (degreeHom R cover V n (generator R cover V n i a c)) = _
    rw [degreeHom_generator, degreeInv_totalGenerator, Equiv.symm_apply_apply]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro φ
    apply AddCommGrpCat.hom_ext
    apply Finsupp.addHom_ext
    intro t c
    change degreeHom R cover V n (degreeInv R cover V n
      (totalGenerator R cover V n ⟨φ, t⟩ c)) = _
    rw [degreeInv_totalGenerator, degreeHom_generator]
    change totalGenerator R cover V n
      ((tupleEquiv cover V n) ((tupleEquiv cover V n).symm ⟨φ, t⟩)) c = _
    rw [Equiv.apply_symm_apply]
    rfl

abbrev mapPower {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    X R cover V q ⟶ X R cover V p :=
  (evalAdd R V).map
    (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).map
        ((FormalCoproduct.forgetOver U).map (familyMapPower cover.family g)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem mapPower_generator {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (i : CategoryTheory.Cech.FreeAbelian.index cover.family q) (a : Shrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family q i)) (c : coeff R V) :
    mapPower R cover V g (generator R cover V q i a c) =
      generator R cover V p (i ∘ g)
        (equivShrink.{m} _ ((equivShrink.{m} _).symm a ≫
          ((familyMapPower cover.family g).φ i).left)) c := by
  have hP : Sigma.ι (summand R cover q) i ≫
      (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).map
          ((FormalCoproduct.forgetOver U).map (familyMapPower cover.family g))) =
      (freeRepresentable R).map ((familyMapPower cover.family g).φ i).left ≫
        Sigma.ι (summand R cover p) (i ∘ g) := by
    change Sigma.ι _ i ≫ Sigma.desc _ = _
    rw [Sigma.ι_desc]
    rfl
  have h : inclusion R cover V q i ≫ mapPower R cover V g =
      (evalAdd R V).map ((freeRepresentable R).map
        ((familyMapPower cover.family g).φ i).left) ≫
          inclusion R cover V p (i ∘ g) := by
    simpa only [inclusion, mapPower, Functor.map_comp] using
      congrArg (fun f ↦ (evalAdd R V).map f) hP
  have h' := ConcreteCategory.congr_hom h (Finsupp.single a c)
  change _ = inclusion R cover V p (i ∘ g)
    ((freeRepresentableMap R ((familyMapPower cover.family g).φ i).left).app (op V)
      (Finsupp.single a c)) at h'
  rw [freeRepresentableMap_eq] at h'
  obtain ⟨a', rfl⟩ := (equivShrink.{m} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection cover.family q i)).surjective a
  obtain ⟨c', rfl⟩ := (equivShrink.{m} (R.obj.obj (op V))).surjective c
  have hm := PresheafOfModules.freeRepresentableOfUnivLEMap_app_single R.obj
    (X := CategoryTheory.Cech.FreeAbelian.intersection cover.family q i)
    (Y := CategoryTheory.Cech.FreeAbelian.intersection cover.family p (i ∘ g))
    ((familyMapPower cover.family g).φ i).left (op V) a' c'
  simpa only [Equiv.symm_apply_apply, generator, ConcreteCategory.comp_apply] using h'.trans
    (congrArg (inclusion R cover V p (i ∘ g)) hm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def totalMapPower {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    totalX R cover V q ⟶ totalX R cover V p :=
  Sigma.desc (fun φ ↦
    (PresheafOfModules.NativeFinsupp.functor (coeff R V)).map (↾fun t ↦ t ∘ g) ≫
      Sigma.ι (fiberX R cover V p) φ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem totalMapPower_generator {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (a : Σ φ : V ⟶ U, Fin (q + 1) → Lift cover V φ) (c : coeff R V) :
    totalMapPower R cover V g (totalGenerator R cover V q a c) =
      totalGenerator R cover V p ⟨a.1, a.2 ∘ g⟩ c := by
  change (Sigma.ι (fiberX R cover V q) a.1 ≫ totalMapPower R cover V g)
    (Finsupp.single a.2 c) = _
  dsimp only [totalMapPower]
  rw [Sigma.ι_desc]
  change Sigma.ι (fiberX R cover V p) a.1
    (Finsupp.mapDomain (fun t ↦ t ∘ g) (Finsupp.single a.2 c)) = _
  rw [Finsupp.mapDomain_single]
  rfl

theorem degreeHom_mapPower {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    degreeHom R cover V q ≫ totalMapPower R cover V g =
      mapPower R cover V g ≫ degreeHom R cover V p := by
  apply hom_ext R cover V q
  intro i a c
  change totalMapPower R cover V g (degreeHom R cover V q (generator R cover V q i a c)) =
    degreeHom R cover V p (mapPower R cover V g (generator R cover V q i a c))
  rw [degreeHom_generator, totalMapPower_generator, mapPower_generator, degreeHom_generator]
  exact congrArg (fun t ↦ totalGenerator R cover V p t c)
    (tupleEquiv_reindex cover V g ⟨i, a⟩).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem totalSimplicial_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    (totalSimplicial R cover V).map f = totalMapPower R cover V f.unop.toOrderHom := by
  apply Sigma.hom_ext
  intro φ
  change colimit.ι ((diagram R cover V).obj a) (Discrete.mk φ) ≫
    colim.map ((diagram R cover V).map f) = Sigma.ι (fiberX R cover V a.unop.len) φ ≫ Sigma.desc _
  rw [colimit.ι_map, Sigma.ι_desc]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The generator calculation commutes with every simplex map. -/
def simplicialIso : simplicial R cover V ≅ totalSimplicial R cover V :=
  NatIso.ofComponents (fun n ↦ degreeIso R cover V n.unop.len) (by
    intro a b f
    symm
    change degreeHom R cover V a.unop.len ≫ (totalSimplicial R cover V).map f =
      mapPower R cover V f.unop.toOrderHom ≫ degreeHom R cover V b.unop.len
    rw [totalSimplicial_map]
    exact degreeHom_mapPower R cover V f.unop.toOrderHom)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Insert the supplied first vertex in a nonempty fiber. An empty fiber is zero. -/
theorem fiber_exactAt_succ (φ : V ⟶ U) (n : ℕ) :
    ((alternatingFaceMapComplex _).obj (fiberSimplicial R cover V φ)).ExactAt (n + 1) := by
  classical
  cases isEmpty_or_nonempty (Lift cover V φ) with
  | inl h =>
    letI := h
    apply HomologicalComplex.ExactAt.of_isZero
    change IsZero (AddCommGrpCat.of ((Fin (n + 2) → Lift cover V φ) →₀ coeff R V))
    exact AddCommGrpCat.isZero_of_subsingleton _
  | inr h =>
    obtain ⟨s⟩ := h
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
        ((PresheafOfModules.NativeFinsupp.functor (coeff R V)).obj PUnit.{m + 1})
          (n + 1) (Nat.succ_ne_zero n))
      (((CategoryTheory.Cech.FreeAbelian.SliceContraction.tupleExtraDegeneracy s).map
        (PresheafOfModules.NativeFinsupp.functor (coeff R V))).homotopyEquiv.toHomologyIso (n + 1))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coproduct of the actual fiber contractions proves positive exactness. -/
theorem exactAt_succ (n : ℕ) :
    ((alternatingFaceMapComplex _).obj (simplicial R cover V)).ExactAt (n + 1) := by
  letI : HasExactColimitsOfShape (Discrete (V ⟶ U)) AddCommGrpCat.{m} :=
    HasExactColimitsOfShape.of_domain_equivalence _
      (Discrete.equivalence (equivShrink.{m} (V ⟶ U)).symm)
  let hE : JointlyReflectIsomorphisms (fun φ : Discrete (V ⟶ U) ↦
      (CategoryTheory.evaluation (Discrete (V ⟶ U)) AddCommGrpCat.{m}).obj φ) :=
    { isIso η hη := by
        letI : ∀ φ, IsIso (η.app φ) := hη
        exact NatIso.isIso_of_isIso_app η }
  have hd : ((alternatingFaceMapComplex _).obj (diagram R cover V)).ExactAt (n + 1) := by
    apply (hE.exactAt_iff _ _).2
    intro φ
    change ((alternatingFaceMapComplex _ ⋙
      ((CategoryTheory.evaluation _ _).obj φ).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj _).ExactAt (n + 1)
    rw [map_alternatingFaceMapComplex]
    exact fiber_exactAt_succ R cover V φ.as n
  have h := hd.map (colim (J := Discrete (V ⟶ U)) (C := AddCommGrpCat.{m}))
  change ((alternatingFaceMapComplex _ ⋙
    (colim (J := Discrete (V ⟶ U)) (C := AddCommGrpCat.{m})).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (diagram R cover V)).ExactAt (n + 1) at h
  rw [map_alternatingFaceMapComplex] at h
  exact h.of_iso ((alternatingFaceMapComplex _).mapIso (simplicialIso R cover V)).symm

end NativeContraction

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Native free covering chains are exact in positive degrees. The proof uses
the actual fibers of maps to the target, including empty fibers. -/
theorem coverComplex_exactAt_succ {U : C} (cover : Cover.{0} U) (n : ℕ) :
    (coverComplex R cover).ExactAt (n + 1) := by
  let hE : JointlyReflectIsomorphisms (fun V : Cᵒᵖ ↦
      NativeContraction.evalAdd R V.unop) :=
    { isIso f hf := by
        letI : ∀ V, IsIso (f.app V) := fun V ↦ by
          letI : IsIso ((forget₂ (ModuleCat.{m} (R.obj.obj V)) AddCommGrpCat.{m}).map
            (f.app V)) := hf V
          exact isIso_of_reflects_iso (f.app V)
            (forget₂ (ModuleCat.{m} (R.obj.obj V)) AddCommGrpCat.{m})
        let e := PresheafOfModules.isoMk (fun V ↦ asIso (f.app V))
          (fun {X Y} g ↦ f.naturality g)
        have he : e.hom = f := by ext; rfl
        rw [← he]
        infer_instance }
  apply (hE.exactAt_iff _ _).2
  intro V
  change ((AlgebraicTopology.alternatingFaceMapComplex _ ⋙
    (NativeContraction.evalAdd R V.unop).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj _).ExactAt (n + 1)
  rw [AlgebraicTopology.map_alternatingFaceMapComplex]
  exact NativeContraction.exactAt_succ R cover V.unop n


namespace NativeHom

abbrev sectionFamily (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) :
    X.I → AddCommGrpCat.{max m u} :=
  fun i ↦ (AddCommGrpCat.uliftFunctor.{u, m}).obj (M.presheaf.obj (op (X.obj i)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def component (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) (i : X.I) :
    (preadditiveYoneda.obj M).obj
      (op (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).obj X)) ⟶ sectionFamily R M X i :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ ULift.up (homAddEquiv R (X.obj i) M
        (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ a))
      map_zero' := by apply ULift.ext; simp
      map_add' := by intros; apply ULift.ext; simp [Preadditive.comp_add] }

def hom (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) :
    (preadditiveYoneda.obj M).obj
      (op (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).obj X)) ⟶ ∏ᶜ sectionFamily R M X :=
  Pi.lift (component R M X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def inv (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) :
    ∏ᶜ sectionFamily R M X ⟶ (preadditiveYoneda.obj M).obj
      (op (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).obj X)) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ Sigma.desc fun i ↦
        (homAddEquiv R (X.obj i) M).symm ((Pi.π (sectionFamily R M X) i x).down)
      map_zero' := by
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_desc, comp_zero]
        change (homAddEquiv R (X.obj i) M).symm
          (((Pi.π (sectionFamily R M X) i).hom 0).down) = 0
        rw [(Pi.π (sectionFamily R M X) i).hom.map_zero]
        exact (homAddEquiv R (X.obj i) M).symm.map_zero
      map_add' := by
        intro x y
        apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_desc, Preadditive.comp_add, Sigma.ι_desc, Sigma.ι_desc]
        change (homAddEquiv R (X.obj i) M).symm
          (((Pi.π (sectionFamily R M X) i).hom (x + y)).down) = _
        rw [(Pi.π (sectionFamily R M X) i).hom.map_add]
        exact (homAddEquiv R (X.obj i) M).symm.map_add _ _ }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Both inverse formulas are the original coproduct descent and identity evaluation;
the lift only reconciles the Hom universe with the module carrier universe. -/
def formalIso (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) :
    (preadditiveYoneda.obj M).obj
      (op (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).obj X)) ≅ ∏ᶜ sectionFamily R M X where
  hom := hom R M X
  inv := inv R M X
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    ext a : 1
    change Sigma.desc _ = a
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    change (homAddEquiv R (X.obj i) M).symm
      (((hom R M X ≫ Pi.π (sectionFamily R M X) i) a).down) = _
    rw [hom, Pi.lift_π]
    exact (homAddEquiv R (X.obj i) M).symm_apply_apply _
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc]
    change inv R M X ≫ (Pi.lift _ ≫ Pi.π (sectionFamily R M X) i) = _
    rw [Pi.lift_π]
    apply AddCommGrpCat.hom_ext
    ext x : 1
    apply ULift.ext
    change homAddEquiv R (X.obj i) M
      (Sigma.ι (fun j : X.I ↦ (freeRepresentable R).obj (X.obj j)) i ≫ Sigma.desc _) = _
    rw [Sigma.ι_desc]
    exact (homAddEquiv R (X.obj i) M).apply_symm_apply _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem formalIso_naturality (M : PresheafOfModules.{m} R.obj)
    {X Y : FormalCoproduct.{0} C} (f : X ⟶ Y) :
    (preadditiveYoneda.obj M).map
      (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).map f).op ≫ (formalIso R M X).hom =
      (formalIso R M Y).hom ≫
        Pi.lift (fun i : X.I ↦ Pi.π (sectionFamily R M Y) (f.f i) ≫
          AddCommGrpCat.uliftFunctor.{u, m}.map (M.presheaf.map (f.φ i).op)) := by
  apply Pi.hom_ext
  intro i
  simp only [formalIso, hom, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
  apply AddCommGrpCat.hom_ext
  ext a : 1
  change ULift.up (formalHomSectionsEquiv R M X
      (((FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
        (freeRepresentable R)).map f ≫ a) i) =
    ULift.up (M.map (f.φ i).op (formalHomSectionsEquiv R M Y a (f.f i)))
  exact congrArg ULift.up (formalHomSectionsEquiv_naturality R M f a i)

abbrev cosimplicial {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    CosimplicialObject AddCommGrpCat.{max m u} :=
  (familyCech cover.family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj
      (freeRepresentable R)).rightOp ⋙ preadditiveYoneda.obj M

/-- All faces and degeneracies commute with the actual Hom/sections calculation. -/
def cosimplicialIso {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    cosimplicial R cover M ≅
      (FormalCoproduct.cosimplicialObjectFunctor (familyCech cover.family)).obj
        ((restrictPresheafToOver U).obj (M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u, m})) :=
  NatIso.ofComponents
    (fun n ↦ formalIso R M
      ((FormalCoproduct.forgetOver U).obj ((familyCech cover.family).obj (op n))))
    (fun f ↦ formalIso_naturality R M
      ((FormalCoproduct.forgetOver U).map ((familyCech cover.family).map f.op)))

abbrev cochain {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    CochainComplex AddCommGrpCat.{max m u} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (cosimplicial R cover M)

/-- The Hom complex compares with Čech after the canonical coefficient lift. -/
def cochainIso {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    cochain R cover M ≅
      (CategoryTheory.Cech.Coefficients.cochainFunctor.{max m u} cover.family).obj
        (M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u, m}) :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso (cosimplicialIso R cover M)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem cochain_d {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) (n : ℕ) :
    (cochain R cover M).d n (n + 1) =
      (preadditiveYoneda.obj M).map ((coverComplex R cover).d (n + 1) n).op := by
  let E := familyCech cover.family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{0} C (PresheafOfModules.{m} R.obj)).obj (freeRepresentable R)
  calc
    _ = AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial R cover M) n :=
      CochainComplex.of_d
        (fun k ↦ (cosimplicial R cover M).obj (SimplexCategory.mk k))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial R cover M)) n
    _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (preadditiveYoneda.obj M).map (SimplicialObject.δ E i).op := rfl
    _ = (preadditiveYoneda.obj M).map
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • SimplicialObject.δ E i).op := by
      simp only [op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
    _ = _ := congrArg (fun d : E.obj (op (SimplexCategory.mk (n + 1))) ⟶
      E.obj (op (SimplexCategory.mk n)) ↦ (preadditiveYoneda.obj M).map d.op)
      (AlgebraicTopology.alternatingFaceMapComplex_obj_d E n).symm

/-- The canonical product comparison for the coefficient lift, using only
products indexed by this particular formal family. -/
def liftFormalIso (M : PresheafOfModules.{m} R.obj) (X : FormalCoproduct.{0} C) :
    (AddCommGrpCat.uliftFunctor.{u, m}).obj
      (∏ᶜ fun i : X.I ↦ M.presheaf.obj (op (X.obj i))) ≅
      ∏ᶜ fun i : X.I ↦
        (AddCommGrpCat.uliftFunctor.{u, m}).obj (M.presheaf.obj (op (X.obj i))) :=
  PreservesProduct.iso (AddCommGrpCat.uliftFunctor.{u, m})
    (fun i : X.I ↦ M.presheaf.obj (op (X.obj i)))

@[reassoc]
theorem liftFormalIso_hom_π (M : PresheafOfModules.{m} R.obj)
    (X : FormalCoproduct.{0} C) (i : X.I) :
    (liftFormalIso R M X).hom ≫
      Pi.π (fun j : X.I ↦ AddCommGrpCat.uliftFunctor.{u, m}.obj
        (M.presheaf.obj (op (X.obj j)))) i =
      AddCommGrpCat.uliftFunctor.{u, m}.map
        (Pi.π (fun j : X.I ↦ M.presheaf.obj (op (X.obj j))) i) :=
  piComparison_comp_π (AddCommGrpCat.uliftFunctor.{u, m})
    (fun j : X.I ↦ M.presheaf.obj (op (X.obj j))) i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem liftFormalIso_naturality (M : PresheafOfModules.{m} R.obj)
    {X Y : FormalCoproduct.{0} C} (f : X ⟶ Y) :
    AddCommGrpCat.uliftFunctor.{u, m}.map
      (Pi.lift (fun i : X.I ↦ Pi.π
        (fun j : Y.I ↦ M.presheaf.obj (op (Y.obj j))) (f.f i) ≫ M.presheaf.map (f.φ i).op)) ≫
        (liftFormalIso R M X).hom =
      (liftFormalIso R M Y).hom ≫
        Pi.lift (fun i : X.I ↦ Pi.π
          (fun j : Y.I ↦ AddCommGrpCat.uliftFunctor.{u, m}.obj
            (M.presheaf.obj (op (Y.obj j)))) (f.f i) ≫
          AddCommGrpCat.uliftFunctor.{u, m}.map (M.presheaf.map (f.φ i).op)) := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, liftFormalIso_hom_π, Pi.lift_π]
  rw [← Category.assoc, liftFormalIso_hom_π, ← Functor.map_comp]
  rw [Pi.lift_π]
  exact (AddCommGrpCat.uliftFunctor.{u, m}).map_comp _ _

def liftCosimplicialIso {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    ((FormalCoproduct.cosimplicialObjectFunctor (familyCech cover.family)).obj
      ((restrictPresheafToOver U).obj M.presheaf)) ⋙ AddCommGrpCat.uliftFunctor.{u, m} ≅
      (FormalCoproduct.cosimplicialObjectFunctor (familyCech cover.family)).obj
        ((restrictPresheafToOver U).obj (M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u, m})) :=
  NatIso.ofComponents
    (fun n ↦ liftFormalIso R M
      ((FormalCoproduct.forgetOver U).obj ((familyCech cover.family).obj (op n))))
    (fun f ↦ liftFormalIso_naturality R M
      ((FormalCoproduct.forgetOver U).map ((familyCech cover.family).map f.op)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lift commutes with the native Čech construction via its product comparison. -/
def liftCochainIso {U : C} (cover : Cover.{0} U) (M : PresheafOfModules.{m} R.obj) :
    ((AddCommGrpCat.uliftFunctor.{u, m}).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((CategoryTheory.Cech.Coefficients.cochainFunctor.{m} cover.family).obj M.presheaf) ≅
      (CategoryTheory.Cech.Coefficients.cochainFunctor.{max m u} cover.family).obj
        (M.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u, m}) := by
  change ((AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
    (AddCommGrpCat.uliftFunctor.{u, m}).mapHomologicalComplex (ComplexShape.up ℕ)).obj _)
      ≅ _
  rw [CategoryTheory.Cech.Coefficients.map_alternatingCofaceMapComplex.{0}
    (AddCommGrpCat.uliftFunctor.{u, m})]
  exact (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso
    (liftCosimplicialIso R cover M)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Hom into an actual module injective preserves exactness of the covering chain. -/
theorem exactAt_succ {U : C} (cover : Cover.{0} U)
    (M : PresheafOfModules.{m} R.obj) [Injective M] (n : ℕ) :
    (cochain R cover M).ExactAt (n + 1) := by
  let H := preadditiveYoneda.obj M
  letI : PreservesFiniteColimits
      (forget₂ (ModuleCat.{max m u} (End M)) AddCommGrpCat.{max m u}) := by
    constructor
    intro K _ _
    constructor
    intro D
    exact preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.HasColimit.isColimitColimitCocone D) (colimit.isColimit _)
  letI : H.PreservesHomology := by
    exact Functor.preservesHomologyOfExact
      (preadditiveYonedaObj M ⋙ forget₂ (ModuleCat.{max m u} (End M)) AddCommGrpCat.{max m u})
  have he := ((HomologicalComplex.exactAt_iff'
    (coverComplex R cover).op n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mp
      (coverComplex_exactAt_succ R cover n).op).map H
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mpr
  apply ShortComplex.exact_of_iso _ he
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change (cochain R cover M).d n (n + 1) = H.map _
    exact cochain_d R cover M n
  · change (cochain R cover M).d (n + 1) (n + 2) = H.map _
    exact cochain_d R cover M (n + 1)

/-- A faithful exact coefficient lift reflects the established native exactness. -/
theorem native_exactAt_succ {U : C} (cover : Cover.{0} U)
    (M : PresheafOfModules.{m} R.obj) [Injective M] (n : ℕ) :
    ((CategoryTheory.Cech.Coefficients.cochainFunctor.{m} cover.family).obj M.presheaf).ExactAt
      (n + 1) := by
  let hE : JointlyReflectIsomorphisms (fun _ : Unit ↦ AddCommGrpCat.uliftFunctor.{u, m}) :=
    { isIso f hf := by
        letI := hf ()
        exact isIso_of_reflects_iso f AddCommGrpCat.uliftFunctor }
  apply (hE.exactAt_iff _ _).2
  intro _
  exact ((exactAt_succ R cover M n).of_iso (cochainIso R cover M)).of_iso
    (liftCochainIso R cover M).symm

end NativeHom

end NativeRepresented

section Represented

variable [UnivLE.{max v r, m}]
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- The sheafification of the actual shrunk represented free module. Only
arrows and ring carriers must fit in the module universe. -/
def freeSheaf (X : C) : SheafOfModules.{m} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    (PresheafOfModules.freeRepresentableOfUnivLE R.obj X)

/-- Both directions are the actual sheafification adjunction followed by
shrunk Yoneda; no choice of representing object or unproved inverse is used. -/
def freeSheafHomEquiv (X : C) (F : SheafOfModules.{m} R) :
    (freeSheaf R X ⟶ F) ≃ F.val.obj (op X) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ F).trans
    (PresheafOfModules.freeRepresentableOfUnivLEEquiv R.obj)

omit [UnivLE.{max v r, m}] in
/-- Injectivity is retained in module presheaves by the module adjunction. -/
theorem injective_val (F : SheafOfModules.{m} R) [Injective F] : Injective F.val :=
  Injective.injective_of_adjoint
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)) F

end Represented

/-- Positive Čech vanishing for native injective modules. The actual free
covering chain contracts fiberwise; module-Hom identifies its dual with Čech
after a faithful exact coefficient lift. Site objects and slices need not be small. -/
theorem native_cech_vanishing_of_injective
    [UnivLE.{max v r, m}] [HasSheafify J AddCommGrpCat.{m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    {U : C} (cover : Cover.{0} U) [Finite cover.toFormalCoproduct.I]
    (F : SheafOfModules.{m} R) [Injective F] (n : ℕ) (hn : 0 < n) :
    IsZero (cohomology R cover F n) := by
  letI : Injective F.val := injective_val R F
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (NativeHom.native_exactAt_succ R cover F.val p).isZero_homology

/-- Positive native Čech vanishing, retaining the historical public interface. -/
theorem isZero_cohomology_of_injective
    [UnivLE.{max v r, m}] [HasSheafify J AddCommGrpCat.{m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    {U : C} (cover : Cover.{0} U) [Finite cover.toFormalCoproduct.I]
    (F : SheafOfModules.{m} R) [Injective F] (n : ℕ) (hn : 0 < n) :
    IsZero (cohomology R cover F n) :=
  native_cech_vanishing_of_injective R cover F n hn

/-- Čech acyclicity with native coefficients on a sieve-cofinal finite system. -/
structure IsAcyclic (F : SheafOfModules.{m} R) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{0} U)) : Prop
    extends FiniteSieveSystem J B Cov where
  isZero_cohomology : ∀ ⦃U : C⦄ {cover : Cover.{0} U}, cover ∈ Cov U →
    ∀ n : ℕ, 0 < n → IsZero (cohomology R cover F n)

/-- Native injective module coefficients satisfy the Čech predicate. -/
theorem isAcyclic_of_injective
    [UnivLE.{max v r, m}] [HasSheafify J AddCommGrpCat.{m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    (F : SheafOfModules.{m} R) [Injective F]
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) : IsAcyclic R F B Cov where
  toFiniteSieveSystem := hCov
  isZero_cohomology := by
    intro U cover hcover n hn
    letI := hCov.finite hcover
    exact isZero_cohomology_of_injective R cover F n hn

/-- On injectives both native theories vanish. The right-hand theory is exactly
Objectwise's right-derived module evaluation, with the original module carriers. -/
theorem injective_cech_and_objectwise_isZero
    [UnivLE.{max v r, m}] [HasSheafify J AddCommGrpCat.{m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [HasInjectiveResolutions (SheafOfModules.{m} R)]
    {U : C} (cover : Cover.{0} U) [Finite cover.toFormalCoproduct.I]
    (F : SheafOfModules.{m} R) [Injective F] (n : ℕ) (hn : 0 < n) :
    IsZero (cohomology R cover F n) ∧
      IsZero (SheafOfModules.cohomologyOverObject R F U n) :=
  ⟨isZero_cohomology_of_injective R cover F n hn,
    SheafOfModules.isZero_cohomologyOverObject_of_injective R F U n hn⟩


section Acyclicity

variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sieve cofinality applied to the image sieve gives local lifts on a selected
finite cover. Vanishing of its first obstruction glues these lifts globally. -/
theorem surjective_right
    {S : ShortComplex (SheafOfModules.{m} R)} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hF : IsAcyclic R S.X₁ B Cov) {U : C} (hU : U ∈ B) :
    Function.Surjective (S.g.val.app (op U)) := by
  letI : PreservesFiniteColimits (toSheaf.{m} R) :=
    @SheafOfModules.toSheaf_preservesFiniteColimits_native C _ J
      (inferInstance : HasWeakSheafify J AddCommGrpCat.{m})
      (inferInstance : J.WEqualsLocallyBijective AddCommGrpCat.{m}) R
  let T := S.map (toSheaf R)
  have hT : T.ShortExact := hS.map_of_exact (toSheaf R)
  letI := hT.epi_g
  letI := CategoryTheory.Sheaf.Cech.isLocallySurjective_of_epi T.g
  intro s
  obtain ⟨cover, hcover, hlifts⟩ := hF.cofinal hU
    (Presheaf.imageSieve T.g.hom s) (Presheaf.imageSieve_mem J T.g.hom s)
  exact CategoryTheory.Sheaf.Cech.exists_lift_of_isZero_h1 cover.family T hT
    (hF.coversTop hcover) (hF.isZero_cohomology hcover 1 (by decide)) s hlifts

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The section sequence is short exact at every selected intersection, hence
so is the actual native Čech complex sequence. -/
theorem shortExact_cechComplex
    {S : ShortComplex (SheafOfModules.{m} R)} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hF : IsAcyclic R S.X₁ B Cov)
    {U : C} {cover : Cover.{0} U} (hcover : cover ∈ Cov U) :
    ((S.map (toSheaf R)).map (sheafToPresheaf J AddCommGrpCat.{m} ⋙
      CategoryTheory.Cech.Coefficients.cochainFunctor cover.family)).ShortExact := by
  letI : PreservesFiniteColimits (toSheaf.{m} R) :=
    @SheafOfModules.toSheaf_preservesFiniteColimits_native C _ J
      (inferInstance : HasWeakSheafify J AddCommGrpCat.{m})
      (inferInstance : J.WEqualsLocallyBijective AddCommGrpCat.{m}) R
  let T := S.map (toSheaf R)
  have hT : T.ShortExact := hS.map_of_exact (toSheaf R)
  rw [ShortComplex.map_comp]
  apply CategoryTheory.Cech.Coefficients.cochainFunctor_shortExact_of_intersections
  intro n i
  let E := sheafToPresheaf J AddCommGrpCat.{m} ⋙
    (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{m}).obj
      (op (cover.intersection n i))
  change (T.map E).ShortExact
  letI : PreservesFiniteLimits E := by dsimp only [E]; infer_instance
  letI := hT.mono_f
  refine { exact := hT.exact.map_of_mono_of_preservesKernel E inferInstance inferInstance
           mono_f := by change Mono (E.map T.f); infer_instance
           epi_g := ?_ }
  exact (AddCommGrpCat.epi_iff_surjective _).2
    (surjective_right R hS hF (hF.intersections_mem hcover n i))

/-- Quotient closure needs acyclicity of the middle module, with no assertion
about injectivity after forgetting module structure. -/
theorem quotient
    {S : ShortComplex (SheafOfModules.{m} R)} (hS : S.ShortExact)
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hF : IsAcyclic R S.X₁ B Cov) (hI : IsAcyclic R S.X₂ B Cov) :
    IsAcyclic R S.X₃ B Cov where
  toFiniteSieveSystem := hF.toFiniteSieveSystem
  isZero_cohomology := by
    intro U cover hcover p hp
    exact ((shortExact_cechComplex R hS hF hcover).homology_exact₃ p (p + 1)
      (ComplexShape.up_mk p (p + 1) rfl)).isZero_X₂
        ((hI.isZero_cohomology hcover p hp).eq_of_src _ _)
        ((hF.isZero_cohomology hcover (p + 1) (Nat.zero_lt_succ p)).eq_of_tgt _ _)

/-- The cokernel is the categorical module cokernel, rather than a selected
quotient or an externally supplied comparison isomorphism. -/
theorem cokernel_of_mono
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    {F I : SheafOfModules.{m} R} (f : F ⟶ I) [Mono f]
    (hF : IsAcyclic R F B Cov) (hI : IsAcyclic R I B Cov) :
    IsAcyclic R (cokernel f) B Cov := by
  have hS : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := by change Mono f; infer_instance
      epi_g := by change Epi (cokernel.π f); infer_instance }
  exact quotient R hS hF hI

/-- Injective-middle-term specialization of quotient closure. -/
theorem quotient_of_injective
    [UnivLE.{max v r, m}]
    {S : ShortComplex (SheafOfModules.{m} R)} (hS : S.ShortExact)
    [Injective S.X₂] {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hF : IsAcyclic R S.X₁ B Cov) : IsAcyclic R S.X₃ B Cov :=
  quotient R hS hF (isAcyclic_of_injective R S.X₂ hF.toFiniteSieveSystem)

section DimensionShift

variable [HasInjectiveResolutions (SheafOfModules.{m} R)]

open CategoryTheory.Functor.RightDerived.ResolutionConnecting

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary module-valued long exact sequence supplies dimension shifting.
At degree zero the hypothesis is epimorphy of the actual evaluation map. -/
theorem isZero_native_succ_of_shortExact
    {S : ShortComplex (SheafOfModules.{m} R)} (hS : S.ShortExact)
    [Injective S.X₂] (U : C) (n : ℕ)
    (hzero : Epi ((evaluation R (op U)).map S.g))
    (hprev : 0 < n → IsZero (cohomologyOverObject R S.X₃ U n)) :
    IsZero (cohomologyOverObject R S.X₁ U (n + 1)) := by
  let E := evaluation R (op U)
  let T := (sequence hS).map (E.mapHomologicalComplex (ComplexShape.up ℕ))
  have hT : T.ShortExact := mapped_shortExact hS E
  have hmid : IsZero (T.X₂.homology (n + 1)) :=
    (isZero_cohomologyOverObject_of_injective R S.X₂ U (n + 1)
      (Nat.zero_lt_succ n)).of_iso ((middleResolution hS).isoRightDerivedObj E (n + 1)).symm
  have hδ : hT.δ n (n + 1) rfl = 0 := by
    cases n with
    | zero =>
      let B := middleResolution hS
      let Q := rightResolution (S := S)
      have hBQ : B.ι.f 0 ≫ (projection hS).f 0 = S.g ≫ Q.ι.f 0 := by
        simpa [B, Q, middleResolution, augmentationMap, projection] using
          augmentation_right hS
      have hnat : E.map S.g ≫ (E.toRightDerivedZero.app S.X₃ ≫
          (Q.isoRightDerivedObj E 0).hom) =
          (E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom) ≫
            HomologicalComplex.homologyMap T.g 0 := by
        rw [← Category.assoc, E.toRightDerivedZero.naturality, Category.assoc,
          InjectiveResolution.isoRightDerivedObj_hom_naturality
            S.g B Q (projection hS) hBQ E 0]
        simp only [Category.assoc]
        rfl
      letI := hzero
      haveI : Epi ((E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom) ≫
          HomologicalComplex.homologyMap T.g 0) := by
        rw [← hnat]
        infer_instance
      haveI : Epi (HomologicalComplex.homologyMap T.g 0) :=
        epi_of_epi (E.toRightDerivedZero.app S.X₂ ≫ (B.isoRightDerivedObj E 0).hom)
          (HomologicalComplex.homologyMap T.g 0)
      exact (cancel_epi (HomologicalComplex.homologyMap T.g 0)).1
        (by simpa using hT.comp_δ 0 1 rfl)
    | succ n =>
      exact ((hprev (Nat.zero_lt_succ n)).of_iso
        ((rightResolution (S := S)).isoRightDerivedObj E (n + 1)).symm).eq_of_src _ _
  exact ((hT.homology_exact₁ n (n + 1) rfl).isZero_X₂ hδ
    (hmid.eq_of_tgt _ _)).of_iso
      ((leftResolution (S := S)).isoRightDerivedObj E (n + 1))

/-- Cofinal Čech acyclicity implies vanishing of the ordinary right-derived
module evaluation functor. The resolution and the long exact sequence stay in
module sheaves throughout. -/
theorem isZero_cohomologyOverObject
    [UnivLE.{max v r, m}]
    {F : SheafOfModules.{m} R} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{0} U)} (hF : IsAcyclic R F B Cov)
    {U : C} (hU : U ∈ B) {p : ℕ} (hp : 0 < p) :
    IsZero (cohomologyOverObject R F U p) := by
  suffices h : ∀ n : ℕ, ∀ G : SheafOfModules.{m} R,
      IsAcyclic R G B Cov → IsZero (cohomologyOverObject R G U (n + 1)) by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    exact h n F hF
  intro n
  induction n with
  | zero =>
    intro G hG
    let f := (injectiveResolution G).ι.f 0
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := (injectiveResolution G).injective 0
    have hepi : Epi ((evaluation R (op U)).map S.g) :=
      (ModuleCat.epi_iff_surjective _).2
        (surjective_right R hS hG hU)
    exact isZero_native_succ_of_shortExact R hS U 0 hepi
      (fun h ↦ (Nat.lt_irrefl 0 h).elim)
  | succ n ih =>
    intro G hG
    let f := (injectiveResolution G).ι.f 0
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact f
        mono_f := by change Mono f; infer_instance
        epi_g := by change Epi (cokernel.π f); infer_instance }
    letI : Injective S.X₂ := (injectiveResolution G).injective 0
    have hepi : Epi ((evaluation R (op U)).map S.g) :=
      (ModuleCat.epi_iff_surjective _).2
        (surjective_right R hS hG hU)
    exact isZero_native_succ_of_shortExact R hS U (n + 1) hepi
      (fun _ ↦ ih S.X₃ (quotient_of_injective R hS hG))

end DimensionShift

end Acyclicity

end SheafOfModules.CofinalCech.Native
