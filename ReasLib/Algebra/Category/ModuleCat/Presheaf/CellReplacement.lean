module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# A displayed cell replacement, with its original augmentation

Given F→K, attach in degree n the free presheaf on local pairs (x,y) satisfying
dx=phi(y) and dy=0. Its differential is y and its augmentation is x. Start
from zero and take the countable colimit. This simultaneously supplies cycles
and kills every augmentation-kernel cycle at the following stage. No complex,
map or generator is selected from a resolution-existence theorem.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject
noncomputable section
universe u uC vC

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_of_cycle_lifts {R : Type u} [Ring R]
    {A B : ShortComplex (ModuleCat.{u} R)} (a : A ⟶ B)
    (hs : ∀ x : B.X₂, B.g x = 0 → ∃ y : A.X₂, A.g y = 0 ∧ a.τ₂ y = x)
    (hi : ∀ y : A.X₂, A.g y = 0 →
      ∀ x : B.X₁, B.f x = a.τ₂ y → ∃ z : A.X₁, A.f z = y) :
    ShortComplex.QuasiIso a := by
  let H₁ := A.moduleCatLeftHomologyData
  let H₂ := B.moduleCatLeftHomologyData
  let γ := ShortComplex.leftHomologyMapData a H₁ H₂
  have hK (y : LinearMap.ker A.g.hom) :
      (γ.φK y : LinearMap.ker B.g.hom).val = a.τ₂ y.val := by
    have h := ConcreteCategory.congr_hom γ.commi y
    change (γ.φK y : LinearMap.ker B.g.hom).val = a.τ₂ y.val at h
    exact h
  have hπ (y : LinearMap.ker A.g.hom) : γ.φH (H₁.π y) = H₂.π (γ.φK y) :=
    ConcreteCategory.congr_hom γ.commπ y
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (γ.φH).hom).mpr
    intro q hq
    obtain ⟨y, rfl⟩ := (LinearMap.range A.moduleCatToCycles).mkQ_surjective q
    rw [show (LinearMap.range A.moduleCatToCycles).mkQ y = H₁.π y from rfl,
      hπ] at hq
    obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    have hx' : B.f x = a.τ₂ (y : A.X₂) := by
      have := congrArg Subtype.val hx
      exact this.trans (hK y)
    obtain ⟨z, hz⟩ := hi y y.property x hx'
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨z, Subtype.ext hz⟩
  · intro q
    obtain ⟨x, rfl⟩ := (LinearMap.range B.moduleCatToCycles).mkQ_surjective q
    obtain ⟨y, hy, hxy⟩ := hs x x.property
    refine ⟨H₁.π ⟨y, hy⟩, ?_⟩
    rw [hπ]
    congr 1
    apply Subtype.ext
    exact (hK ⟨y, hy⟩).trans hxy

namespace PresheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] (R : Cᵒᵖ ⥤ RingCat.{u})

abbrev Complex := CochainComplex (PresheafOfModules.{u} R) ℤ

variable {R} {F K : Complex R} (φ : F ⟶ K)

/-- The literal local attaching data, including the original comparison. -/
structure Cell (n : ℤ) (U : Cᵒᵖ) : Type u where
  x : (K.X n).obj U
  y : (F.X (n + 1)).obj U
  dx : (K.d n (n + 1)).app U x = (φ.f (n + 1)).app U y
  dy : (F.d (n + 1) ((n + 1) + 1)).app U y = 0

/-- Restriction is the original restriction on the two specified coordinates. -/
def restrictCell (n : ℤ) {U V : Cᵒᵖ} (f : U ⟶ V) (c : Cell φ n U) : Cell φ n V where
  x := (K.X n).map f c.x
  y := (F.X (n + 1)).map f c.y
  dx := by
    simp only [naturality_apply, c.dx]
  dy := by
    rw [naturality_apply, c.dy]
    exact ((F.X ((n + 1) + 1)).map f).hom.map_zero

def cells (n : ℤ) : Cᵒᵖ ⥤ Type u where
  obj U := Cell φ n U
  map f := ↾restrictCell φ n f
  map_id U := by
    ext c
    change restrictCell φ n (𝟙 U) c = c
    cases c
    simp [restrictCell]
  map_comp f g := by
    ext c
    change restrictCell φ n (f ≫ g) c = restrictCell φ n g (restrictCell φ n f c)
    dsimp only [restrictCell]
    congr 1 <;> simp only [map_comp_apply]

def freeCells (n : ℤ) : PresheafOfModules.{u} R := freeObj (R := R) (cells φ n)

/-- Send each actual free generator to its first coordinate x. -/
def evaluateX (n : ℤ) : freeCells φ n ⟶ K.X n :=
  freeObjDesc {
    app U := ↾fun c : Cell φ n U => c.x
    naturality := by
      intro U V f
      rfl }

/-- Send each actual free generator to its boundary coordinate y. -/
def evaluateY (n : ℤ) : freeCells φ n ⟶ F.X (n + 1) :=
  freeObjDesc {
    app U := ↾fun c : Cell φ n U => c.y
    naturality := by
      intro U V f
      rfl }

theorem evaluateX_d (n : ℤ) :
    evaluateX φ n ≫ K.d n (n + 1) = evaluateY φ n ≫ φ.f (n + 1) := by
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro c
  change (K.d n (n + 1)).app U (ModuleCat.freeDesc _ (ModuleCat.freeMk c)) =
    (φ.f (n + 1)).app U (ModuleCat.freeDesc _ (ModuleCat.freeMk c))
  rw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  exact c.dx

theorem evaluateY_d (n : ℤ) :
    evaluateY φ n ≫ F.d (n + 1) ((n + 1) + 1) = 0 := by
  ext U : 1
  apply ModuleCat.free_hom_ext
  intro c
  change (F.d (n + 1) ((n + 1) + 1)).app U
    (ModuleCat.freeDesc _ (ModuleCat.freeMk c)) = 0
  rw [ModuleCat.freeDesc_apply]
  exact c.dy

def nextTerm (n : ℤ) : PresheafOfModules.{u} R := F.X n ⊞ freeCells φ n

/-- The attached-cell differential: old differential on the first summand,
the specified y on the new generators, and no new-component contribution. -/
def nextDifferential (n : ℤ) : nextTerm φ n ⟶ nextTerm φ (n + 1) :=
  biprod.desc (F.d n (n + 1) ≫ biprod.inl) (evaluateY φ n ≫ biprod.inl)

theorem nextDifferential_sq (n : ℤ) :
    nextDifferential φ n ≫ nextDifferential φ (n + 1) = 0 := by
  dsimp only [nextDifferential, nextTerm]
  apply biprod.hom_ext'
  · rw [← Category.assoc, biprod.inl_desc, Category.assoc, biprod.inl_desc,
      ← Category.assoc, F.d_comp_d, zero_comp]
    exact comp_zero.symm
  · rw [← Category.assoc, biprod.inr_desc, Category.assoc, biprod.inl_desc,
      ← Category.assoc, evaluateY_d, zero_comp]
    exact comp_zero.symm

def nextComplex : Complex R :=
  CochainComplex.of (nextTerm φ) (nextDifferential φ) (nextDifferential_sq φ)

def nextAugmentation : nextComplex φ ⟶ K where
  f n := biprod.desc (φ.f n) (evaluateX φ n)
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [nextComplex]
    rw [CochainComplex.of_d]
    dsimp only [nextDifferential, nextTerm]
    apply biprod.hom_ext'
    · rw [← Category.assoc, biprod.inl_desc, ← Category.assoc, biprod.inl_desc,
        Category.assoc, biprod.inl_desc]
      exact φ.comm i (i + 1)
    · rw [← Category.assoc, biprod.inr_desc, ← Category.assoc, biprod.inr_desc,
        Category.assoc, biprod.inl_desc]
      exact evaluateX_d φ i

def inclusion : F ⟶ nextComplex φ where
  f _ := biprod.inl
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [nextComplex]
    rw [CochainComplex.of_d]
    exact biprod.inl_desc _ _

theorem inclusion_augmentation : inclusion φ ≫ nextAugmentation φ = φ := by
  ext n : 1
  exact biprod.inl_desc (φ.f n) (evaluateX φ n)

/-- The augmentation sends every new generator to its prescribed x. -/
theorem augmentation_generator (n : ℤ) (U : Cᵒᵖ) (c : Cell φ n U) :
    ((biprod.inr : freeCells φ n ⟶ nextTerm φ n) ≫ (nextAugmentation φ).f n).app U
      (ModuleCat.freeMk c) = c.x := by
  exact (congrArg (fun f : freeCells φ n ⟶ K.X n => f.app U (ModuleCat.freeMk c))
    (biprod.inr_desc (φ.f n) (evaluateX φ n))).trans (ModuleCat.freeDesc_apply _ _)

/-- The boundary of a new generator is its specified old-stage cycle. -/
theorem differential_generator (n : ℤ) (U : Cᵒᵖ) (c : Cell φ n U) :
    ((biprod.inr : freeCells φ n ⟶ nextTerm φ n) ≫ nextDifferential φ n).app U
      (ModuleCat.freeMk c) =
        (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app U c.y := by
  unfold nextDifferential
  rw [biprod.inr_desc]
  change (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app U
    ((evaluateY φ n).app U (ModuleCat.freeMk c)) = _
  dsimp only [evaluateY, freeObjDesc]
  erw [ModuleCat.freeDesc_apply]
  rfl

/-- Every local cycle in the target already has a cycle lift after one attachment. -/
theorem nextAugmentation_surjective_on_cycles (n : ℤ) (U : Cᵒᵖ)
    (x : (K.X n).obj U) (hx : (K.d n (n + 1)).app U x = 0) :
    ∃ z : (nextTerm φ n).obj U,
      ((nextAugmentation φ).f n).app U z = x ∧
        (nextDifferential φ n).app U z = 0 := by
  let c : Cell φ n U :=
    { x := x
      y := 0
      dx := hx.trans (map_zero _).symm
      dy := map_zero _ }
  refine ⟨(biprod.inr : freeCells φ n ⟶ nextTerm φ n).app U (ModuleCat.freeMk c),
    augmentation_generator φ n U c, ?_⟩
  exact (differential_generator φ n U c).trans (map_zero _)

/-- An augmentation-kernel cycle becomes a boundary at the next attachment, with an
augmentation-zero primitive supplied by the literal cell `(0, y)`. -/
theorem inclusion_kills_augmentation_kernel_cycle (n : ℤ) (U : Cᵒᵖ)
    (y : (F.X (n + 1)).obj U)
    (hy : (F.d (n + 1) ((n + 1) + 1)).app U y = 0)
    (hφ : (φ.f (n + 1)).app U y = 0) :
    ∃ z : (nextTerm φ n).obj U,
      ((nextAugmentation φ).f n).app U z = 0 ∧
        (nextDifferential φ n).app U z =
          (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app U y := by
  let c : Cell φ n U :=
    { x := 0
      y := y
      dx := (map_zero _).trans hφ.symm
      dy := hy }
  exact ⟨(biprod.inr : freeCells φ n ⟶ nextTerm φ n).app U (ModuleCat.freeMk c),
    augmentation_generator φ n U c, differential_generator φ n U c⟩

/-- A stage stores its real map to the original K. -/
structure Stage (K : Complex R) where
  complex : Complex R
  augmentation : complex ⟶ K

def Stage.next (s : Stage K) : Stage K := ⟨nextComplex s.augmentation, nextAugmentation s.augmentation⟩

def seed (K : Complex R) : Stage K := ⟨0, 0⟩

def stage (K : Complex R) : ℕ → Stage K
  | 0 => seed K
  | n + 1 => (stage K n).next

def transition (K : Complex R) (n : ℕ) : (stage K n).complex ⟶ (stage K (n + 1)).complex :=
  inclusion (stage K n).augmentation

def diagram (K : Complex R) : ℕ ⥤ Complex R := Functor.ofSequence (transition K)

/-- The explicit colimit of the displayed attaching tower. -/
def replacement (K : Complex R) : Complex R := colimit (diagram K)

def augmentationCocone (K : Complex R) : Cocone (diagram K) where
  pt := K
  ι := NatTrans.ofSequence (fun n => (stage K n).augmentation) (by
    intro n
    exact (congrArg (fun f => f ≫ (stage K (n + 1)).augmentation)
      (Functor.ofSequence_map_homOfLE_succ (transition K) n)).trans
        ((inclusion_augmentation (stage K n).augmentation).trans (Category.comp_id _).symm))

/-- The canonical comparison to the original input, not an arbitrary quasi-isomorphism. -/
def augmentation (K : Complex R) : replacement K ⟶ K :=
  colimit.desc (diagram K) (augmentationCocone K)

theorem stage_augmentation (K : Complex R) (n : ℕ) :
    colimit.ι (diagram K) n ≫ augmentation K = (stage K n).augmentation :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every compatible local boundary pair is filled in the displayed cell colimit. -/
theorem augmentation_lift_pair (K : Complex R) (n : ℤ) (U : Cᵒᵖ)
    (x : (K.X n).obj U) (y : ((replacement K).X (n + 1)).obj U)
    (hxy : (K.d n (n + 1)).app U x = ((augmentation K).f (n + 1)).app U y)
    (hy : ((replacement K).d (n + 1) ((n + 1) + 1)).app U y = 0) :
    ∃ z : ((replacement K).X n).obj U,
      ((augmentation K).f n).app U z = x ∧
        ((replacement K).d n (n + 1)).app U z = y := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} (R.obj U))) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let E (i : ℤ) := HomologicalComplex.eval (PresheafOfModules.{u} R) (ComplexShape.up ℤ) i ⋙
    evaluation R U ⋙ forget (ModuleCat (R.obj U))
  have hc (i : ℤ) : IsColimit ((E i).mapCocone (colimit.cocone (diagram K))) :=
    by
      dsimp only [E]
      exact isColimitOfPreserves _ (colimit.isColimit (diagram K))
  obtain ⟨s, ys, hys⟩ := Types.jointly_surjective_of_isColimit (hc (n + 1)) y
  change ((stage K s).complex.X (n + 1)).obj U at ys
  change ((colimit.ι (diagram K) s).f (n + 1)).app U ys = y at hys
  have hdy : ((colimit.ι (diagram K) s).f ((n + 1) + 1)).app U
      (((stage K s).complex.d (n + 1) ((n + 1) + 1)).app U ys) = 0 := by
    change ((((stage K s).complex.d (n + 1) ((n + 1) + 1) ≫
      (colimit.ι (diagram K) s).f ((n + 1) + 1)).app U) ys) = 0
    erw [← (colimit.ι (diagram K) s).comm]
    change ((replacement K).d (n + 1) ((n + 1) + 1)).app U
      (((colimit.ι (diagram K) s).f (n + 1)).app U ys) = 0
    rwa [hys]
  have heq : ((E ((n + 1) + 1)).mapCocone (colimit.cocone (diagram K))).ι.app s
      (((stage K s).complex.d (n + 1) ((n + 1) + 1)).app U ys) =
      ((E ((n + 1) + 1)).mapCocone (colimit.cocone (diagram K))).ι.app s (0 : ((stage K s).complex.X ((n + 1) + 1)).obj U) :=
    by
      change ((colimit.ι (diagram K) s).f ((n + 1) + 1)).app U
        (((stage K s).complex.d (n + 1) ((n + 1) + 1)).app U ys) =
        ((colimit.ι (diagram K) s).f ((n + 1) + 1)).app U 0
      rw [hdy, map_zero]
  obtain ⟨t, a, ha⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hc ((n + 1) + 1)) _ _).mp heq
  let yt := (((diagram K).map a).f (n + 1)).app U ys
  have hyt : ((colimit.ι (diagram K) t).f (n + 1)).app U yt = y := by
    change ((((diagram K).map a ≫ colimit.ι (diagram K) t).f (n + 1)).app U) ys = y
    rw [colimit.w]
    exact hys
  have hyt_d : ((stage K t).complex.d (n + 1) ((n + 1) + 1)).app U yt = 0 := by
    change (((((diagram K).map a).f (n + 1) ≫
      (stage K t).complex.d (n + 1) ((n + 1) + 1)).app U) ys) = 0
    erw [((diagram K).map a).comm]
    change (((diagram K).map a).f ((n + 1) + 1)).app U
      (((stage K s).complex.d (n + 1) ((n + 1) + 1)).app U ys) = 0
    change (((diagram K).map a).f ((n + 1) + 1)).app U
      (((stage K s).complex.d (n + 1) ((n + 1) + 1)).app U ys) =
      (((diagram K).map a).f ((n + 1) + 1)).app U 0 at ha
    exact ha.trans (map_zero _)
  have hyt_aug : ((stage K t).augmentation.f (n + 1)).app U yt =
      ((augmentation K).f (n + 1)).app U y := by
    rw [← hyt]
    change _ = (((colimit.ι (diagram K) t ≫ augmentation K).f (n + 1)).app U) yt
    rw [stage_augmentation]
    rfl
  let c : Cell (stage K t).augmentation n U :=
    { x := x, y := yt, dx := hxy.trans hyt_aug.symm, dy := hyt_d }
  let zt : ((stage K (t + 1)).complex.X n).obj U :=
    (biprod.inr : freeCells (stage K t).augmentation n ⟶
      nextTerm (stage K t).augmentation n).app U (ModuleCat.freeMk c)
  refine ⟨((colimit.ι (diagram K) (t + 1)).f n).app U zt, ?_, ?_⟩
  · change (((colimit.ι (diagram K) (t + 1) ≫ augmentation K).f n).app U) zt = x
    rw [stage_augmentation]
    exact augmentation_generator (stage K t).augmentation n U c
  · change ((((colimit.ι (diagram K) (t + 1)).f n ≫
      (replacement K).d n (n + 1)).app U) zt) = y
    erw [(colimit.ι (diagram K) (t + 1)).comm]
    have hd : ((diagram K).obj (t + 1)).d n (n + 1) =
        nextDifferential (stage K t).augmentation n := by
      change (nextComplex (stage K t).augmentation).d n (n + 1) = _
      simp only [nextComplex, CochainComplex.of_d]
    rw [hd]
    change ((colimit.ι (diagram K) (t + 1)).f (n + 1)).app U
      ((nextDifferential (stage K t).augmentation n).app U zt) = y
    have hz := differential_generator (stage K t).augmentation n U c
    change (nextDifferential (stage K t).augmentation n).app U zt =
      ((transition K t).f (n + 1)).app U yt at hz
    rw [hz]
    change (((transition K t ≫ colimit.ι (diagram K) (t + 1)).f (n + 1)).app U) yt = y
    rw [← Functor.ofSequence_map_homOfLE_succ (transition K) t]
    exact (congrArg (fun b : (stage K t).complex ⟶ replacement K =>
      (b.f (n + 1)).app U yt) (colimit.w (diagram K) (homOfLE (t.le_add_right 1)))).trans hyt

/- The displayed augmentation is surjective on every section.  First lift the
boundary of the chosen target element to a cycle, then apply the pair-lifting
lemma to that cycle and the original element. -/
theorem augmentation_surjective (K : Complex R) (n : ℤ) (U : Cᵒᵖ)
    : ∀ x, ∃ z, ((augmentation K).f n).app U z = x := by
  intro x
  have hcycle : (K.d (n + 1) ((n + 1) + 1)).app U
      ((K.d n (n + 1)).app U x) = 0 := by
    change ((K.d n (n + 1) ≫ K.d (n + 1) ((n + 1) + 1)).app U) x = 0
    rw [K.d_comp_d]
    rfl
  obtain ⟨y, hy, hdy⟩ := augmentation_lift_pair K (n + 1) U
    ((K.d n (n + 1)).app U x) 0
    (hcycle.trans (map_zero _).symm) (map_zero _)
  obtain ⟨z, hz, _⟩ := augmentation_lift_pair K n U x y
    (by simpa [hy]) hdy
  exact ⟨z, hz⟩

instance augmentation_epi (K : Complex R) (n : ℤ) : Epi ((augmentation K).f n) :=
  PresheafOfModules.epi_of_surjective (fun {U} => augmentation_surjective K n U)

set_option backward.isDefEq.respectTransparency false in
/-- Every target cycle is added at stage1; every source cycle in the kernel
of augmentation is killed by its displayed (boundary,cycle) cell at the next
stage. Filtered colimits of modules are exact, degree by degree. -/
theorem augmentation_quasiIso (K : Complex R) : QuasiIso (augmentation K) := by
  suffices ∀ n : ℤ, QuasiIsoAt (augmentation K) (n + 1) by
    constructor
    intro i
    simpa using this (i - 1)
  intro n
  rw [quasiIsoAt_iff' (augmentation K) n (n + 1) ((n + 1) + 1) (by simp) (by simp)]
  let a := (HomologicalComplex.shortComplexFunctor' (PresheafOfModules.{u} R)
    (ComplexShape.up ℤ) n (n + 1) ((n + 1) + 1)).map (augmentation K)
  have hEval (U : Cᵒᵖ) : ShortComplex.QuasiIso ((evaluation R U).mapShortComplex.map a) := by
    apply quasiIso_of_cycle_lifts
    · intro x hx
      obtain ⟨y, haug, hd⟩ := augmentation_lift_pair K (n + 1) U x 0
        (hx.trans (map_zero _).symm) (map_zero _)
      exact ⟨y, hd, haug⟩
    · intro y hy x hx
      obtain ⟨z, _, hz⟩ := augmentation_lift_pair K n U x y hx hy
      exact ⟨z, hz⟩
  have hU (U : Cᵒᵖ) : IsIso ((ShortComplex.homologyMap a).app U) :=
    ((MorphismProperty.isomorphisms (ModuleCat (R.obj U))).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso
        (ShortComplex.homologyFunctorIso (evaluation R U))).app (Arrow.mk a))).1
      ((ShortComplex.quasiIso_iff _).1 (hEval U))
  rw [ShortComplex.quasiIso_iff]
  letI : Mono (ShortComplex.homologyMap a) := PresheafOfModules.mono_of_injective
    (fun {U} ↦ (ModuleCat.mono_iff_injective _).mp (by haveI := hU U; infer_instance))
  letI : Epi (ShortComplex.homologyMap a) := PresheafOfModules.epi_of_surjective
    (fun {U} ↦ (ModuleCat.epi_iff_surjective _).mp (by haveI := hU U; infer_instance))
  exact isIso_of_mono_of_epi (ShortComplex.homologyMap a)

end PresheafOfModules.CellReplacement
