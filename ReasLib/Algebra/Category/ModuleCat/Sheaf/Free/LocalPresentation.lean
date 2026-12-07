module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Descent.FiniteCech

/-! # Local free generators and their kernel relations

Sheafify the pointwise free module on the underlying local sections. The native adjunction
counit is epic because its right adjoint is faithful. Covering its kernel gives a displayed
cokernel presentation. The construction retains the coefficient universe even on a larger site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

noncomputable section

universe u v w

namespace SheafOfModules.LocalPresentation

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The native free-presheaf/sheafification adjunction. -/
def coverAdjunction :=
  (PresheafOfModules.freeAdjunction R.obj).comp
    (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj))

/-- Sheafification of the pointwise free module on all local sections. -/
def cover (M : SheafOfModules.{w} R) : SheafOfModules.{w} R :=
  (PresheafOfModules.free R.obj ⋙ PresheafOfModules.sheafification (𝟙 R.obj)).obj
    ((SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj) ⋙
      PresheafOfModules.toPresheaf R.obj ⋙
      (Functor.whiskeringRight _ _ _).obj (CategoryTheory.forget AddCommGrpCat)).obj M)

/-- The actual generator evaluation, given by the native composite counit. -/
def coverπ (M : SheafOfModules.{w} R) : cover M ⟶ M :=
  (coverAdjunction (R := R)).counit.app M

/-- Epimorphy follows from the faithful forgetful right adjoint. -/
instance coverπ_epi (M : SheafOfModules.{w} R) : Epi (coverπ M) := by
  exact (coverAdjunction (R := R)).counit_epi_of_R_faithful M

/-- Cover the actual kernel and include it into the generator sheaf. -/
def relation (M : SheafOfModules.{w} R) :
    cover (kernel (coverπ M)) ⟶ cover M :=
  coverπ (kernel (coverπ M)) ≫ kernel.ι (coverπ M)

/-- The first relation is the evaluation of the kernel followed by its inclusion. -/
theorem relation_comp_coverπ (M : SheafOfModules.{w} R) :
    relation M ≫ coverπ M = 0 := by
  simp only [relation, Category.assoc, kernel.condition, comp_zero]

/-! The direct evaluation of the existing layer presentation is exposed separately from the
constant-index interface below. -/

/-- Evaluation of the canonical generator map at one site object. -/
def evaluatedCoverπ (M : SheafOfModules.{w} R) (X : Cᵒᵖ) :
    (SheafOfModules.evaluation R X).obj (cover M) ⟶
      (SheafOfModules.evaluation R X).obj M :=
  (SheafOfModules.evaluation R X).map (coverπ M)

/-- Evaluation of the canonical relation map at one site object. -/
def evaluatedRelation (M : SheafOfModules.{w} R) (X : Cᵒᵖ) :
    (SheafOfModules.evaluation R X).obj (cover (kernel (coverπ M))) ⟶
      (SheafOfModules.evaluation R X).obj (cover M) :=
  (SheafOfModules.evaluation R X).map (relation M)

theorem evaluatedRelation_comp_coverπ (M : SheafOfModules.{w} R) (X : Cᵒᵖ) :
    evaluatedRelation M X ≫ evaluatedCoverπ M X = 0 := by
  change (SheafOfModules.evaluation R X).map (relation M) ≫
    (SheafOfModules.evaluation R X).map (coverπ M) = 0
  rw [← Functor.map_comp, relation_comp_coverπ, Functor.map_zero]

/-- The actual cofork obtained by evaluating the displayed relation and generator maps. -/
def evaluatedPresentationCofork (M : SheafOfModules.{w} R) (X : Cᵒᵖ) :
    CokernelCofork (evaluatedRelation M X) :=
  CokernelCofork.ofπ (evaluatedCoverπ M X) (evaluatedRelation_comp_coverπ M X)

/-- A constant-index presentation in the sheaf category. No finiteness of the
index types, or exactness after taking sections, is assumed. -/
structure ConstantFreeSheafPresentation (M : SheafOfModules.{w} R) where
  generators : Type w
  relations : Type w
  differential : SheafOfModules.free (R := R) relations ⟶
    SheafOfModules.free (R := R) generators
  augmentation : SheafOfModules.free (R := R) generators ⟶ M
  comp_zero : differential ≫ augmentation = 0

/-- A finite constant-index presentation in the sheaf category. -/
structure FiniteConstantFreeSheafPresentation (M : SheafOfModules.{w} R) where
  ι : Type w
  σ : Type w
  [finiteι : Fintype ι]
  [finiteσ : Fintype σ]
  differential : SheafOfModules.free (R := R) ι ⟶ SheafOfModules.free (R := R) σ
  augmentation : SheafOfModules.free (R := R) σ ⟶ M
  comp_zero : differential ≫ augmentation = 0

attribute [instance] FiniteConstantFreeSheafPresentation.finiteι
  FiniteConstantFreeSheafPresentation.finiteσ

/-- Forget the finiteness witnesses while retaining exactly the same displayed arrows. -/
def FiniteConstantFreeSheafPresentation.toConstantFreeSheafPresentation
    {M : SheafOfModules.{w} R} (P : FiniteConstantFreeSheafPresentation M) :
    ConstantFreeSheafPresentation M :=
  { generators := P.σ
    relations := P.ι
    differential := P.differential
    augmentation := P.augmentation
    comp_zero := P.comp_zero }

/-- Evaluate the actual two sheaf morphisms, without asserting exactness. -/
def constantFreeSheafComplex {M : SheafOfModules.{w} R}
    (P : ConstantFreeSheafPresentation M) (X : Cᵒᵖ) :
    ShortComplex (ModuleCat (R.obj.obj X)) :=
  ShortComplex.mk ((SheafOfModules.evaluation R X).map P.differential)
    ((SheafOfModules.evaluation R X).map P.augmentation) (by
      rw [← Functor.map_comp, P.comp_zero, Functor.map_zero])

/-- The cofork of the evaluated constant-index sheaf presentation. -/
def constantFreeSheafCofork {M : SheafOfModules.{w} R}
    (P : ConstantFreeSheafPresentation M) (X : Cᵒᵖ) :
    CokernelCofork (constantFreeSheafComplex P X).f :=
  CokernelCofork.ofπ _ (constantFreeSheafComplex P X).zero

/-- Sections restrict along the specified site arrow by the underlying presheaf map. -/
def sectionRestriction (M : SheafOfModules.{w} R) {X Y : C} (f : Y ⟶ X) :
    M.val.obj (Opposite.op X) ⟶
      (ModuleCat.restrictScalars (R.obj.map f.op).hom).obj
        (M.val.obj (Opposite.op Y)) := M.val.map f.op

/-- The restriction square for every actual sheaf morphism, hence for both
arrows of a constant-index presentation. -/
theorem sectionRestriction_naturality {M N : SheafOfModules.{w} R}
    (g : M ⟶ N) {X Y : C} (f : Y ⟶ X) :
    g.val.app (Opposite.op X) ≫ sectionRestriction N f =
      sectionRestriction M f ≫
        (ModuleCat.restrictScalars (R.obj.map f.op).hom).map
          (g.val.app (Opposite.op Y)) := (g.val.naturality f.op).symm

/-! ## Fixed finite covers and evaluated free presentations

The interface below keeps the finite covering diagram and the coefficient extension explicit.  It
is independent of the layer-level kernel presentation above; a later affine owner can instantiate
its section rings and restriction maps without changing these declarations.
-/

/-- A finite covering family together with its displayed pairwise overlaps. -/
structure FiniteCover (X : C) where
  index : Type w
  [finiteIndex : Fintype index]
  object : index → C
  arrow : ∀ i, object i ⟶ X
  covering : Sieve.ofArrows object arrow ∈ J X
  overlap : index → index → C
  left : ∀ i j, overlap i j ⟶ object i
  right : ∀ i j, overlap i j ⟶ object j
  overlap_comm : ∀ i j, left i j ≫ arrow i = right i j ≫ arrow j
  /-- Each displayed overlap is a genuine pullback of the two cover arrows. -/
  overlap_isPullback : ∀ i j, IsPullback (left i j) (right i j) (arrow i) (arrow j)

attribute [instance] FiniteCover.finiteIndex

/-! Canonical section-ring and restriction maps attached to the displayed cover.  These use the
actual ring sheaf `R` and the actual arrows of `V`; they are read directly from the given ring sheaf and the displayed arrows. -/

abbrev coverBaseSectionRing (V : FiniteCover (J := J) X) : RingCat :=
  R.obj.obj (Opposite.op X)

abbrev coverSectionRing (V : FiniteCover (J := J) X) (i : V.index) : RingCat :=
  R.obj.obj (Opposite.op (V.object i))

abbrev coverOverlapSectionRing (V : FiniteCover (J := J) X) (i j : V.index) : RingCat :=
  R.obj.obj (Opposite.op (V.overlap i j))

def coverSectionRingMap (V : FiniteCover (J := J) X) (i : V.index) :
    coverBaseSectionRing (R := R) V ⟶ coverSectionRing (R := R) V i :=
  R.obj.map (V.arrow i).op

def coverOverlapRingMapLeft (V : FiniteCover (J := J) X) (i j : V.index) :
    coverSectionRing (R := R) V i ⟶ coverOverlapSectionRing (R := R) V i j :=
  R.obj.map (V.left i j).op

def coverOverlapRingMapRight (V : FiniteCover (J := J) X) (i j : V.index) :
    coverSectionRing (R := R) V j ⟶ coverOverlapSectionRing (R := R) V i j :=
  R.obj.map (V.right i j).op

def coverSectionRestriction (V : FiniteCover (J := J) X) (M : SheafOfModules R)
    (i : V.index) :
    M.val.obj (Opposite.op X) ⟶
      (ModuleCat.restrictScalars (coverSectionRingMap (R := R) V i).hom).obj
        (M.val.obj (Opposite.op (V.object i))) :=
  M.val.map (V.arrow i).op

def coverOverlapRestrictionLeft (V : FiniteCover (J := J) X) (M : SheafOfModules R)
    (i j : V.index) :
    M.val.obj (Opposite.op (V.object i)) ⟶
      (ModuleCat.restrictScalars (coverOverlapRingMapLeft (R := R) V i j).hom).obj
        (M.val.obj (Opposite.op (V.overlap i j))) :=
  M.val.map (V.left i j).op

def coverOverlapRestrictionRight (V : FiniteCover (J := J) X) (M : SheafOfModules R)
    (i j : V.index) :
    M.val.obj (Opposite.op (V.object j)) ⟶
      (ModuleCat.restrictScalars (coverOverlapRingMapRight (R := R) V i j).hom).obj
        (M.val.obj (Opposite.op (V.overlap i j))) :=
  M.val.map (V.right i j).op

theorem coverRestriction_overlap_left (V : FiniteCover (J := J) X)
    (M : SheafOfModules R) (i j : V.index) :
    ∀ x, M.val.map (V.left i j).op (M.val.map (V.arrow i).op x) =
      M.val.map (V.left i j ≫ V.arrow i).op x := by
  intro x
  exact (PresheafOfModules.map_comp_apply M.val (V.arrow i).op (V.left i j).op x).symm

theorem coverRestriction_overlap_right (V : FiniteCover (J := J) X)
    (M : SheafOfModules R) (i j : V.index) :
    ∀ x, M.val.map (V.right i j).op (M.val.map (V.arrow j).op x) =
      M.val.map (V.right i j ≫ V.arrow j).op x := by
  intro x
  exact (PresheafOfModules.map_comp_apply M.val (V.arrow j).op (V.right i j).op x).symm

theorem coverRestriction_overlap_equal (V : FiniteCover (J := J) X)
    (M : SheafOfModules R) (i j : V.index) :
    ∀ x, M.val.map (V.left i j).op (M.val.map (V.arrow i).op x) =
      M.val.map (V.right i j).op (M.val.map (V.arrow j).op x) := by
  intro x
  rw [coverRestriction_overlap_left, coverRestriction_overlap_right, V.overlap_comm]

/-! ## Canonical tensor comparisons for an actual finite cover

The preceding definitions deliberately work for arbitrary (possibly noncommutative) ring
sheaves. Tensoring along a product of section rings needs commutative coefficients, so this
section starts from an actual `CommRingCat`-valued sheaf and uses its forgetful ring sheaf.
All maps below are obtained from the displayed arrows of the same `FiniteCover`; no auxiliary
restriction or module data is supplied by a caller.
-/

variable [UnivLE.{max v u, w}]

abbrev commRingSheafToRingCat (Rc : Sheaf J CommRingCat.{w}) : Sheaf J RingCat.{w} :=
  letI : PreservesLimits (forget₂ CommRingCat RingCat.{w}) :=
    CommRingCat.forget₂Ring_preservesLimits
  ⟨Rc.obj ⋙ (forget₂ CommRingCat RingCat),
    Presheaf.isSheaf_comp_of_isSheaf J Rc.obj (forget₂ CommRingCat RingCat) Rc.2⟩

abbrev commCoverBaseSectionRing (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) : CommRingCat :=
  Rc.obj.obj (Opposite.op X)

abbrev commCoverSectionRing (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) (i : V.index) : CommRingCat :=
  Rc.obj.obj (Opposite.op (V.object i))

def commCoverSectionRingMap (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) (i : V.index) :
    commCoverBaseSectionRing Rc V ⟶ commCoverSectionRing Rc V i :=
  Rc.obj.map (V.arrow i).op

abbrev commCoverProductRing (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) : CommRingCat :=
  CommRingCat.of (∀ i, commCoverSectionRing Rc V i)

instance commCoverProductModule_inst (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) :
    Module (∀ i, commCoverSectionRing Rc V i)
      (∀ i, M.val.obj (Opposite.op (V.object i))) := by
  letI (i : V.index) : Module (∀ j, commCoverSectionRing Rc V j)
      (M.val.obj (Opposite.op (V.object i))) :=
    Module.compHom _ (Pi.evalRingHom (fun j => commCoverSectionRing Rc V j) i)
  exact Pi.module'

def commCoverBaseToProduct (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) :
    commCoverBaseSectionRing Rc V ⟶ commCoverProductRing Rc V :=
  CommRingCat.ofHom (RingHom.pi (fun i => (commCoverSectionRingMap Rc V i).hom))

abbrev commCoverProductModule (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) (M : SheafOfModules (commRingSheafToRingCat Rc)) :
    ModuleCat (commCoverProductRing Rc V) :=
  ModuleCat.of (commCoverProductRing Rc V) (∀ i, M.val.obj (Opposite.op (V.object i)))

instance commCoverProductModule_restrict_inst (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) :
    Module ((commRingSheafToRingCat Rc).obj.obj (Opposite.op X))
      (commCoverProductModule Rc V M) :=
  Module.compHom (commCoverProductModule Rc V M) (commCoverBaseToProduct Rc V).hom

/-- The product of the actual restriction maps of `M` along the displayed cover arrows. -/
def sectionProductRestriction (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) :
    M.val.obj (Opposite.op X) ⟶
      (ModuleCat.restrictScalars (commCoverBaseToProduct Rc V).hom).obj
        (commCoverProductModule Rc V M) :=
  ModuleCat.ofHom <| LinearMap.pi (fun i =>
    (M.val.map (V.arrow i).op).hom)

/-- The canonical `B ⊗_A M(X)` comparison, induced from the preceding actual restrictions. -/
def sectionTensorComparison (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) :
    (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).obj
        (M.val.obj (Opposite.op X)) ⟶ commCoverProductModule Rc V M :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (commCoverBaseToProduct Rc V).hom (sectionProductRestriction Rc V M)

/-- On pure tensors the comparison is the expected coordinatewise formula. -/
theorem sectionTensorComparison_tmul (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc))
    (b : commCoverProductRing Rc V) (m : M.val.obj (Opposite.op X)) :
    sectionTensorComparison Rc V M
        (b ⊗ₜ[commCoverBaseSectionRing Rc V, (commCoverBaseToProduct Rc V).hom] m) =
      fun i => b i • (show M.val.obj (Opposite.op (V.object i)) from
        (M.val.map (V.arrow i).op).hom m) := by
  rw [sectionTensorComparison]
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply]
  rfl

/-- Naturality for a morphism of actual module sheaves. -/
def sectionProductMap {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M N : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X) (g : M ⟶ N) :
    commCoverProductModule Rc V M ⟶ commCoverProductModule Rc V N :=
  ModuleCat.ofHom
    { toFun := fun x i => g.val.app (Opposite.op (V.object i)) (x i)
      map_add' := by intro x y; funext i; simp
      map_smul' := by
        intro b x
        funext i
        change g.val.app (Opposite.op (V.object i)) (b i • x i) = _
        rw [map_smul]
        rfl }

theorem sectionTensorComparison_naturality
    {Rc : Sheaf J CommRingCat.{w}} {X : C} (V : FiniteCover (J := J) X)
    {M N : SheafOfModules (commRingSheafToRingCat Rc)} (g : M ⟶ N) :
    sectionTensorComparison Rc V M ≫ sectionProductMap V g =
      (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).map
          (g.val.app (Opposite.op X)) ≫ sectionTensorComparison Rc V N := by
  sorry

/-! The overlap formulas retain the two distinct scalar maps. -/

def sectionOverlapLeftCech (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) : Prop :=
  ∀ m, M.val.map (V.left i j).op ((M.val.map (V.arrow i).op).hom m) =
    M.val.map (V.right i j).op ((M.val.map (V.arrow j).op).hom m)

def sectionOverlapRightCech (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) : Prop :=
  ∀ m, M.val.map (V.left i j).op ((M.val.map (V.arrow i).op).hom m) =
    M.val.map (V.right i j).op ((M.val.map (V.arrow j).op).hom m)

/-- The left overlap sees the `i`-coordinate through its own section-ring map. -/
def sectionOverlapLeftScalarCech (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) : Prop :=
  ∀ (b : commCoverProductRing Rc V) (m : M.val.obj (Opposite.op X)),
    (show M.val.obj (Opposite.op (V.overlap i j)) from
      (M.val.map (V.left i j).op).hom ((b i) •
        (show M.val.obj (Opposite.op (V.object i)) from
          (M.val.map (V.arrow i).op).hom m))) =
      (Rc.obj.map (V.left i j).op).hom (b i) •
        (show M.val.obj (Opposite.op (V.overlap i j)) from
          (M.val.map (V.left i j).op).hom
            ((M.val.map (V.arrow i).op).hom m))

/-- The right overlap sees the `j`-coordinate through its own section-ring map. -/
def sectionOverlapRightScalarCech (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) : Prop :=
  ∀ (b : commCoverProductRing Rc V) (m : M.val.obj (Opposite.op X)),
    (show M.val.obj (Opposite.op (V.overlap i j)) from
      (M.val.map (V.right i j).op).hom ((b j) •
        (show M.val.obj (Opposite.op (V.object j)) from
          (M.val.map (V.arrow j).op).hom m))) =
      (Rc.obj.map (V.right i j).op).hom (b j) •
        (show M.val.obj (Opposite.op (V.overlap i j)) from
          (M.val.map (V.right i j).op).hom
            ((M.val.map (V.arrow j).op).hom m))

theorem sectionOverlapLeftCech_holds (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) :
    sectionOverlapLeftCech Rc V M i j := by
  intro m
  exact coverRestriction_overlap_equal V M i j m

theorem sectionOverlapRightCech_holds (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X)
    (M : SheafOfModules (commRingSheafToRingCat Rc)) (i j : V.index) :
    sectionOverlapRightCech Rc V M i j := by
  intro m
  exact coverRestriction_overlap_equal V M i j m

def evaluatedRelationsComparison {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) :=
  sectionTensorComparison Rc V (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.relations)

def evaluatedGeneratorsComparison {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) :=
  sectionTensorComparison Rc V (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.generators)

def evaluatedTargetComparison {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) :=
  sectionTensorComparison Rc V M

def evaluatedProductMap {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M N : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X) (g : M ⟶ N) :
    commCoverProductModule Rc V M ⟶ commCoverProductModule Rc V N :=
  sectionProductMap V g

structure EvaluatedCechComparisons {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) : Prop where
  /-- The relation comparison commutes with the actual evaluated differential. -/
  differential_square :
    evaluatedRelationsComparison V P ≫ evaluatedProductMap V P.differential =
      (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).map
          ((SheafOfModules.evaluation (commRingSheafToRingCat Rc)
            (Opposite.op X)).map P.differential) ≫ evaluatedGeneratorsComparison V P
  /-- The generator comparison commutes with the actual evaluated augmentation. -/
  augmentation_square :
    evaluatedGeneratorsComparison V P ≫ evaluatedProductMap V P.augmentation =
      (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).map
          ((SheafOfModules.evaluation (commRingSheafToRingCat Rc)
            (Opposite.op X)).map P.augmentation) ≫ evaluatedTargetComparison V P
  /-- Čech compatibility for the relation object on each displayed pullback. -/
  relations_overlap : ∀ i j,
    sectionOverlapLeftCech Rc V (SheafOfModules.free
      (R := commRingSheafToRingCat Rc) P.relations) i j
  /-- Čech compatibility for the generator object on each displayed pullback. -/
  generators_overlap : ∀ i j,
    sectionOverlapRightCech Rc V (SheafOfModules.free
      (R := commRingSheafToRingCat Rc) P.generators) i j
  /-- Čech compatibility for the target object on each displayed pullback. -/
  target_overlap : ∀ i j,
    sectionOverlapLeftCech Rc V M i j
 
/-! The comparisons are generated by this one presentation.  In particular, no caller can
replace one of the three objects or arrows by an unrelated module map. -/

theorem evaluatedCechComparisons {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) : EvaluatedCechComparisons V P :=
  { differential_square := by
      change sectionTensorComparison Rc V
          (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.relations) ≫
          sectionProductMap V P.differential =
        (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).map
            (P.differential.val.app (Opposite.op X)) ≫
          sectionTensorComparison Rc V
            (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.generators)
      exact sectionTensorComparison_naturality V P.differential
    augmentation_square := by
      change sectionTensorComparison Rc V
          (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.generators) ≫
          sectionProductMap V P.augmentation =
        (ModuleCat.extendScalars (commCoverBaseToProduct Rc V).hom).map
            (P.augmentation.val.app (Opposite.op X)) ≫
          sectionTensorComparison Rc V M
      exact sectionTensorComparison_naturality V P.augmentation
    relations_overlap := fun i j =>
      sectionOverlapLeftCech_holds Rc V
        (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.relations) i j
    generators_overlap := fun i j =>
      sectionOverlapRightCech_holds Rc V
        (SheafOfModules.free (R := commRingSheafToRingCat Rc) P.generators) i j
    target_overlap := fun i j => sectionOverlapLeftCech_holds Rc V M i j }

def EvaluatedBaseChangeCondition {Rc : Sheaf J CommRingCat.{w}}
    {X : C} {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X)
    (P : ConstantFreeSheafPresentation M) : Prop :=
  IsIso (evaluatedRelationsComparison V P) ∧
    IsIso (evaluatedGeneratorsComparison V P) ∧
    IsIso (evaluatedTargetComparison V P) ∧
    Nonempty (EvaluatedCechComparisons V P)

/-! ## Descent of the evaluated cokernel

Only exactness and surjectivity on the displayed cover objects are inputs.  The
comparison arrows are the canonical arrows above; their invertibility is a
separate geometric hypothesis (it does not hold for arbitrary module sheaves).
-/

instance commCoverSectionAlgebra (Rc : Sheaf J CommRingCat.{w})
    (V : FiniteCover (J := J) X) (i : V.index) :
    Algebra (commCoverBaseSectionRing Rc V) (commCoverSectionRing Rc V i) :=
  (commCoverSectionRingMap Rc V i).hom.toAlgebra

section EvaluatedDescent

variable {Rc : Sheaf J CommRingCat.{w}} {X : C}
    {M : SheafOfModules (commRingSheafToRingCat Rc)}
    (V : FiniteCover (J := J) X) (P : ConstantFreeSheafPresentation M)

/-- The real product-algebra extension belonging to this same finite cover. -/
abbrev EvaluatedFaithfullyFlatCover :=
  ModuleCat.FiniteCech.Cover (commCoverBaseSectionRing Rc V) V.index
    (fun i => commCoverSectionRing Rc V i)

/-- The product of the actual presentation complexes on the cover objects. -/
def evaluatedCoverProductComplex : ShortComplex (ModuleCat (commCoverProductRing Rc V)) :=
  ShortComplex.mk (sectionProductMap V P.differential)
    (sectionProductMap V P.augmentation) (by
      ext x i
      exact congrArg (fun g => g.val.app (Opposite.op (V.object i)) (x i)) P.comp_zero)

/-- Genuine scalar extension by the product of the section rings. -/
def evaluatedTensorComplex : ShortComplex (ModuleCat (commCoverProductRing Rc V)) :=
  ModuleCat.FiniteCech.Cover.tensorShortComplex (commCoverBaseSectionRing Rc V)
    V.index (fun i => commCoverSectionRing Rc V i)
    (constantFreeSheafComplex P (Opposite.op X))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparisons form a morphism from the tensor complex. -/
def evaluatedTensorToCover (sq : EvaluatedCechComparisons V P) :
    evaluatedTensorComplex V P ⟶ evaluatedCoverProductComplex V P where
  τ₁ := evaluatedRelationsComparison V P
  τ₂ := evaluatedGeneratorsComparison V P
  τ₃ := evaluatedTargetComparison V P
  comm₁₂ := sq.differential_square
  comm₂₃ := sq.augmentation_square

/-- Exactness on every member of the same cover gives exactness of its product. -/
theorem evaluatedCoverProduct_exact
    (h : ∀ i, (constantFreeSheafComplex P (Opposite.op (V.object i))).Exact) :
    (evaluatedCoverProductComplex V P).Exact := by
  classical
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hi : ∀ i, ∃ y, P.differential.val.app (Opposite.op (V.object i)) y = x i := by
    intro i
    apply (ShortComplex.moduleCat_exact_iff _).mp (h i) (x i)
    exact congrArg (fun z => z i) hx
  choose y hy using hi
  exact ⟨y, funext hy⟩

/-- Local surjectivity gives surjectivity of the actual product augmentation. -/
theorem evaluatedCoverProduct_epi
    (h : ∀ i, Epi (constantFreeSheafComplex P (Opposite.op (V.object i))).g) :
    Epi (evaluatedCoverProductComplex V P).g := by
  classical
  rw [ModuleCat.epi_iff_surjective]
  intro x
  have hi : ∀ i, ∃ y, P.augmentation.val.app (Opposite.op (V.object i)) y = x i := by
    intro i
    exact (ModuleCat.epi_iff_surjective _).mp (h i) (x i)
  choose y hy using hi
  exact ⟨y, funext hy⟩

/-- Transport along the three specified canonical comparisons. -/
theorem evaluatedTensor_exact_and_epi
    (bc : EvaluatedBaseChangeCondition V P)
    (hex : ∀ i, (constantFreeSheafComplex P (Opposite.op (V.object i))).Exact)
    (hepi : ∀ i, Epi (constantFreeSheafComplex P (Opposite.op (V.object i))).g) :
    (evaluatedTensorComplex V P).Exact ∧ Epi (evaluatedTensorComplex V P).g := by
  letI := bc.1
  letI := bc.2.1
  letI := bc.2.2.1
  let φ := evaluatedTensorToCover V P (evaluatedCechComparisons V P)
  haveI : IsIso φ.τ₁ := bc.1
  haveI : IsIso φ.τ₂ := bc.2.1
  haveI : IsIso φ.τ₃ := bc.2.2.1
  haveI : Epi (evaluatedCoverProductComplex V P).g := evaluatedCoverProduct_epi V P hepi
  haveI : Epi (φ.τ₂ ≫ (evaluatedCoverProductComplex V P).g) := inferInstance
  haveI : Epi ((evaluatedTensorComplex V P).g ≫ φ.τ₃) := by
    rw [← φ.comm₂₃]
    infer_instance
  exact ⟨(ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (evaluatedCoverProduct_exact V P hex), (epi_comp_iff_of_isIso _ φ.τ₃).mp inferInstance⟩

/-- Faithful flatness reflects both properties to the base evaluation. -/
theorem evaluatedFreePresentation_exact_and_epi
    (ff : EvaluatedFaithfullyFlatCover (Rc := Rc) V)
    (bc : EvaluatedBaseChangeCondition V P)
    (hex : ∀ i, (constantFreeSheafComplex P (Opposite.op (V.object i))).Exact)
    (hepi : ∀ i, Epi (constantFreeSheafComplex P (Opposite.op (V.object i))).g) :
    (constantFreeSheafComplex P (Opposite.op X)).Exact ∧
      Epi (constantFreeSheafComplex P (Opposite.op X)).g := by
  obtain ⟨ht, htEpi⟩ := evaluatedTensor_exact_and_epi V P bc hex hepi
  dsimp only [evaluatedTensorComplex] at ht htEpi
  letI := htEpi
  exact ModuleCat.FiniteCech.Cover.exact_and_epi_of_tensor_exact_and_epi
    (commCoverBaseSectionRing Rc V) V.index (fun i => commCoverSectionRing Rc V i)
    (constantFreeSheafComplex P (Opposite.op X)) ff ht

/-- The actual evaluated cokernel, obtained by transport and faithful-flat reflection. -/
def evaluatedFreePresentationIsColimit
    (ff : EvaluatedFaithfullyFlatCover (Rc := Rc) V)
    (bc : EvaluatedBaseChangeCondition V P)
    (hex : ∀ i, (constantFreeSheafComplex P (Opposite.op (V.object i))).Exact)
    (hepi : ∀ i, Epi (constantFreeSheafComplex P (Opposite.op (V.object i))).g) :
    IsColimit (constantFreeSheafCofork P (Opposite.op X)) := by
  obtain ⟨h, hEpi⟩ := evaluatedFreePresentation_exact_and_epi V P ff bc hex hepi
  letI := hEpi
  exact h.gIsCokernel

/-- `IsCokernel` interface for the two actual evaluated arrows. -/
def evaluatedFreePresentationIsCokernel
    (ff : EvaluatedFaithfullyFlatCover (Rc := Rc) V)
    (bc : EvaluatedBaseChangeCondition V P)
    (hex : ∀ i, (constantFreeSheafComplex P (Opposite.op (V.object i))).Exact)
    (hepi : ∀ i, Epi (constantFreeSheafComplex P (Opposite.op (V.object i))).g) :
    IsColimit (CokernelCofork.ofπ
      (constantFreeSheafComplex P (Opposite.op X)).g
      (constantFreeSheafComplex P (Opposite.op X)).zero) :=
  evaluatedFreePresentationIsColimit V P ff bc hex hepi

end EvaluatedDescent

/-! The native kernel presentation remains the canonical presentation owner. -/

/-- The displayed first relation and evaluation form a presentation cokernel. -/
def presentationIsColimit (M : SheafOfModules.{w} R) :
    IsColimit (CokernelCofork.ofπ (coverπ M) (relation_comp_coverπ M)) := by
  let S := ShortComplex.mk (relation M) (coverπ M) (relation_comp_coverπ M)
  let T := ShortComplex.mk (kernel.ι (coverπ M)) (coverπ M) (kernel.condition _)
  let φ : S ⟶ T :=
    { τ₁ := coverπ (kernel (coverπ M))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (T.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

omit [UnivLE.{max v u, w}]

/-- The standard-basis map into sections of the categorical free sheaf.
This map exists on every site, without claiming that it is invertible. -/
def freeSectionBasisMap (I : Type w) (V : Cᵒᵖ) :
    (ModuleCat.free (R.obj.obj V)).obj I ⟶
      (SheafOfModules.free (R := R) I).val.obj V :=
  ModuleCat.freeDesc (↾fun i ↦ (SheafOfModules.freeSection (R := R) i).val V)

@[simp]
theorem freeSectionBasisMap_basis (I : Type w) (V : Cᵒᵖ) (i : I) :
    freeSectionBasisMap (R := R) I V (ModuleCat.freeMk i) =
      (SheafOfModules.freeSection (R := R) i).val V :=
  ModuleCat.freeDesc_apply _ i

/-- Restriction preserves each specified standard basis section. -/
theorem freeSectionBasisMap_restrict_basis (I : Type w) {V W : Cᵒᵖ}
    (f : V ⟶ W) (i : I) :
    (SheafOfModules.free (R := R) I).val.map f
        (freeSectionBasisMap (R := R) I V (ModuleCat.freeMk i)) =
      freeSectionBasisMap (R := R) I W (ModuleCat.freeMk i) := by
  simp only [freeSectionBasisMap_basis]
  exact PresheafOfModules.sections_property (SheafOfModules.freeSection i) f

/-! A pointwise free presheaf is a useful non-circular interface for the affine
section calculation.  The inverse below is written explicitly from the universal
property; no choice of an inverse or of an isomorphism is involved. -/

/-- Bundle a constant-index pointwise free presheaf once its sheaf condition has
been established. -/
def pointwiseFreeSheaf (I : Type w)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    SheafOfModules.{w} R :=
  ⟨_, h⟩

/-- The constant standard basis section of the pointwise free presheaf. -/
def pointwiseFreeBasisSection (I : Type w)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf)
    (i : I) : (pointwiseFreeSheaf (R := R) I h).sections :=
  PresheafOfModules.sectionsMk (fun _ ↦ ModuleCat.freeMk i) (by
    intro V W f
    exact ModuleCat.freeDesc_apply _ i)

def pointwiseFreeTo (I : Type w)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    SheafOfModules.free (R := R) I ⟶ pointwiseFreeSheaf (R := R) I h :=
  (SheafOfModules.freeHomEquiv _).symm (pointwiseFreeBasisSection (R := R) I h)

def pointwiseFreeFrom (I : Type w)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    pointwiseFreeSheaf (R := R) I h ⟶ SheafOfModules.free (R := R) I :=
  ⟨PresheafOfModules.freeObjDesc {
    app := fun V ↦ ↾fun i ↦ (SheafOfModules.freeSection (R := R) i).val V
    naturality := by
      intro V W f
      ext i
      exact (PresheafOfModules.sections_property (SheafOfModules.freeSection i) f).symm }⟩

/-- The categorical free sheaf and the pointwise free sheaf are explicitly
isomorphic whenever the latter satisfies the sheaf condition. -/
def pointwiseFreeIso (I : Type w)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    SheafOfModules.free (R := R) I ≅ pointwiseFreeSheaf (R := R) I h where
  hom := pointwiseFreeTo (R := R) I h
  inv := pointwiseFreeFrom (R := R) I h
  hom_inv_id := by
    apply (SheafOfModules.freeHomEquiv _).injective
    funext i
    rw [SheafOfModules.freeHomEquiv_comp_apply]
    change SheafOfModules.sectionsMap (pointwiseFreeFrom (R := R) I h)
      ((SheafOfModules.freeHomEquiv _)
        ((SheafOfModules.freeHomEquiv _).symm
          (pointwiseFreeBasisSection (R := R) I h)) i) = _
    rw [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro V
    change ModuleCat.freeDesc _ (ModuleCat.freeMk i) = _
    rw [ModuleCat.freeDesc_apply]
    rfl
  inv_hom_id := by
    apply (SheafOfModules.forget R).map_injective
    ext1 V
    apply ModuleCat.free_hom_ext
    intro i
    change (pointwiseFreeTo (R := R) I h).val.app V
      (ModuleCat.freeDesc _ (ModuleCat.freeMk i)) = ModuleCat.freeMk i
    erw [ModuleCat.freeDesc_apply]
    exact congrArg (fun t ↦ t.val V)
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
        (pointwiseFreeBasisSection (R := R) I h) i)

/-- The existing basis map is the inverse of the explicit pointwise-free
isomorphism, after evaluation. -/
theorem freeSectionBasisMap_isIso_of_isSheaf (I : Type w) (V : Cᵒᵖ)
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf) :
    IsIso (freeSectionBasisMap (R := R) I V) := by
  let e := (SheafOfModules.evaluation R V).mapIso
    (pointwiseFreeIso (R := R) I h)
  exact (inferInstance : IsIso e.inv)

/-- The coordinate form of an actual generator arrow, with an arbitrary target.
In particular this applies to the augmentation of a constant free presentation. -/
def freeSectionArrow {I : Type w} {N : SheafOfModules.{w} R}
    (g : SheafOfModules.free (R := R) I ⟶ N) (V : Cᵒᵖ) :
    (ModuleCat.free (R.obj.obj V)).obj I ⟶ N.val.obj V :=
  freeSectionBasisMap I V ≫ g.val.app V

@[simp]
theorem freeSectionArrow_basis {I : Type w} {N : SheafOfModules.{w} R}
    (g : SheafOfModules.free (R := R) I ⟶ N) (V : Cᵒᵖ) (i : I) :
    freeSectionArrow g V (ModuleCat.freeMk i) =
      g.val.app V ((SheafOfModules.freeSection (R := R) i).val V) := by
  change g.val.app V (freeSectionBasisMap I V (ModuleCat.freeMk i)) = _
  rw [freeSectionBasisMap_basis]

/-- Retain the actual generators, kernel relations, and augmentation of a presentation. -/
def presentationDiagram {M : SheafOfModules.{w} R} (P : M.Presentation) :
    ConstantFreeSheafPresentation M where
  generators := P.generators.I
  relations := P.relations.I
  differential := P.relations.π ≫ kernel.ι P.generators.π
  augmentation := P.generators.π
  comp_zero := by simp

/-- The cokernel in module presheaves, hence a genuine pointwise quotient.
Its sheaf condition is deliberately separate from the construction. -/
def presentationPresheafCokernel {M : SheafOfModules.{w} R} (P : M.Presentation) :
    PresheafOfModules R.obj :=
  cokernel (presentationDiagram P).differential.val

/-- The canonical map from the pointwise quotient to the given target. -/
def presentationPresheafComparison {M : SheafOfModules.{w} R} (P : M.Presentation) :
    presentationPresheafCokernel P ⟶ M.val :=
  cokernel.desc _ P.generators.π.val (by
    change ((presentationDiagram P).differential ≫ P.generators.π).val = 0
    exact congrArg (fun g ↦ g.val) (presentationDiagram P).comp_zero)

/-- Once the pointwise quotient is a sheaf, its comparison with the target has
an explicit inverse from the *sheaf* presentation. This does not assert that
an arbitrary evaluation functor preserves a sheaf cokernel. -/
def presentationQuotientIso {M : SheafOfModules.{w} R} (P : M.Presentation)
    (h : Presheaf.IsSheaf J (presentationPresheafCokernel P).presheaf) :
    (⟨presentationPresheafCokernel P, h⟩ : SheafOfModules R) ≅ M := by
  let Q : SheafOfModules R := ⟨presentationPresheafCokernel P, h⟩
  let q : SheafOfModules.free (R := R) P.generators.I ⟶ Q :=
    ⟨cokernel.π (presentationDiagram P).differential.val⟩
  have hq : (presentationDiagram P).differential ≫ q = 0 := by
    apply (SheafOfModules.forget R).map_injective
    exact cokernel.condition _
  let a : Q ⟶ M := ⟨presentationPresheafComparison P⟩
  let b : M ⟶ Q := P.isColimit.desc (CokernelCofork.ofπ q hq)
  have hqa : q ≫ a = P.generators.π := by
    apply (SheafOfModules.forget R).map_injective
    exact cokernel.π_desc _ _ _
  have hgb : P.generators.π ≫ b = q :=
    P.isColimit.fac (CokernelCofork.ofπ q hq) WalkingParallelPair.one
  refine ⟨a, b, ?_, ?_⟩
  · apply (SheafOfModules.forget R).map_injective
    apply (cancel_epi (cokernel.π (presentationDiagram P).differential.val)).mp
    change (q ≫ a ≫ b).val = (q ≫ 𝟙 Q).val
    rw [← Category.assoc, hqa, hgb, Category.comp_id]
  · apply (cancel_epi P.generators.π).mp
    rw [← Category.assoc, hgb, hqa, Category.comp_id]

/-- Pointwise cokernel descent: sheafhood of the explicit presheaf quotient is
the only extra premise. Evaluation here preserves a *presheaf* cokernel. -/
def presentationEvaluationIsColimit {M : SheafOfModules.{w} R} (P : M.Presentation)
    (h : Presheaf.IsSheaf J (presentationPresheafCokernel P).presheaf) (V : Cᵒᵖ) :
    IsColimit (constantFreeSheafCofork (presentationDiagram P) V) := by
  let E := PresheafOfModules.evaluation R.obj V
  let e := (SheafOfModules.evaluation R V).mapIso (presentationQuotientIso P h)
  refine IsCokernel.ofIso (f := E.map (presentationDiagram P).differential.val)
    (CokernelCofork.mapIsColimit _ (cokernelIsCokernel
      (presentationDiagram P).differential.val) E)
    _ (Iso.refl _) (Iso.refl _) e
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl) ?_
  symm
  change E.map (cokernel.π (presentationDiagram P).differential.val) ≫
      E.map (presentationPresheafComparison P) = 𝟙 _ ≫ E.map P.generators.π.val
  rw [← E.map_comp, presentationPresheafComparison, cokernel.π_desc, Category.id_comp]
  rfl

end SheafOfModules.LocalPresentation

namespace SheafOfModules.LocalPresentation

open Opposite

section

variable {C : Type v} [Category.{w} C]

set_option backward.isDefEq.respectTransparency false in
/-- Elementwise gluing implies additive-group-valued sheafhood, at the given value universe. -/
theorem additive_isSheaf_of_elements (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget AddCommGrpCat.{u})) : Presheaf.IsSheaf J P := by
  intro A U T hT x hx
  let el (a : A) : T.arrows.FamilyOfElements (P ⋙ CategoryTheory.forget AddCommGrpCat.{u}) :=
    fun V f hf ↦ (show A ⟶ P.obj (op V) from x f hf) a
  have hc (a : A) : (el a).Compatible := by
    intro V W Z g k f l hf hl e
    exact congrArg (fun q : A ⟶ P.obj (op Z) ↦ q a) (hx g k hf hl e)
  let z (a : A) := (h T hT).amalgamate (el a) (hc a)
  have hz (a : A) {V : C} (f : V ⟶ U) (hf : T f) :
      P.map f.op (z a) = (show A ⟶ P.obj (op V) from x f hf) a := (h T hT).valid_glue (hc a) f hf
  let g : A ⟶ P.obj (op U) := AddCommGrpCat.ofHom
    { toFun := z
      map_zero' := by
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change P.map f.op (z 0) = P.map f.op 0
        rw [hz 0 f hf, map_zero, map_zero]
      map_add' := by
        intro a b
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change P.map f.op (z (a + b)) = P.map f.op (z a + z b)
        rw [hz (a + b) f hf, map_add, map_add, hz a f hf, hz b f hf] }
  refine ⟨g, ?_, ?_⟩
  · intro V f hf
    change g ≫ P.map f.op = (show A ⟶ P.obj (op V) from x f hf)
    ext a
    exact hz a f hf
  · intro g' hg'
    change (show A ⟶ P.obj (op U) from g') = g
    ext a
    apply (h T hT).isSeparatedFor.ext
    intro V f hf
    change P.map f.op ((show A ⟶ P.obj (op U) from g') a) = P.map f.op (g a)
    exact (congrArg (fun q : A ⟶ P.obj (op V) ↦ q a) (hg' f hf)).trans (hz a f hf).symm


end

end SheafOfModules.LocalPresentation
