module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.RepresentedCell.Attachment
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# A represented-cell resolution with its original augmentation

Given F→K, attach in degree n a coproduct of represented free modules,
one for each object and local pair (x,y) satisfying
dx=phi(y) and dy=0. Its differential is y and its augmentation is x. Start
from zero and take the countable colimit. This simultaneously supplies cycles
and kills every augmentation-kernel cycle at the following stage. No complex,
map or generator is selected from a resolution-existence theorem.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u uC vC r

set_option backward.isDefEq.respectTransparency false in
private theorem quasiIso_of_cycle_lifts {R : Type r} [Ring R]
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

namespace PresheafOfModules.RepresentedCell

variable {C : Type uC} [Category.{vC} C] {R : Cᵒᵖ ⥤ RingCat.{r}}

/-- Complexes in the chosen section universe; site objects may be larger when small. -/
abbrev ResolutionComplex (R : Cᵒᵖ ⥤ RingCat.{r}) :=
  CochainComplex (PresheafOfModules.{u} R) ℤ

variable [UnivLE.{max vC r, u}] [Small.{u} C]

/-- Every literal local boundary pair has its displayed generator filler. -/
theorem nextAugmentation_lift_pair {F K : ResolutionComplex R} (φ : F ⟶ K) (n : ℤ)
    (U : Cᵒᵖ) (c : Cell φ n U.unop) :
    ∃ z : (nextTerm φ n).obj U,
      ((nextAugmentation φ).f n).app U z = c.x ∧
      (nextDifferential φ n).app U z =
        (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app U c.y := by
  have h : ∀ l : Label φ n, ∃ z : (nextTerm φ n).obj (op l.1),
      ((nextAugmentation φ).f n).app _ z = l.2.x ∧
      (nextDifferential φ n).app _ z =
        (biprod.inl : F.X (n + 1) ⟶ nextTerm φ (n + 1)).app _ l.2.y := by
    intro l
    obtain ⟨a, rfl⟩ := (equivShrink.{u} (Label φ n)).symm.surjective l
    exact ⟨(biprod.inr : freeCells φ n ⟶ nextTerm φ n).app _ (generator φ n a),
      augmentation_generator φ n a, differential_generator φ n a⟩
  exact h ⟨U.unop, c⟩

/-- A stage stores its real map to the original K. -/
structure Stage (K : ResolutionComplex R) where
  complex : ResolutionComplex R
  augmentation : complex ⟶ K

variable {K : ResolutionComplex R}

def Stage.next (s : Stage K) : Stage K := ⟨nextComplex s.augmentation, nextAugmentation s.augmentation⟩

def seed (K : ResolutionComplex R) : Stage K := ⟨0, 0⟩

def stage (K : ResolutionComplex R) : ℕ → Stage K
  | 0 => seed K
  | n + 1 => (stage K n).next

def transition (K : ResolutionComplex R) (n : ℕ) : (stage K n).complex ⟶ (stage K (n + 1)).complex :=
  inclusion (stage K n).augmentation

def diagram (K : ResolutionComplex R) : ℕ ⥤ ResolutionComplex R := Functor.ofSequence (transition K)

/-- The explicit colimit of the displayed attaching tower. -/
def replacement (K : ResolutionComplex R) : ResolutionComplex R := colimit (diagram K)

def augmentationCocone (K : ResolutionComplex R) : Cocone (diagram K) where
  pt := K
  ι := NatTrans.ofSequence (fun n => (stage K n).augmentation) (by
    intro n
    exact (congrArg (fun f => f ≫ (stage K (n + 1)).augmentation)
      (Functor.ofSequence_map_homOfLE_succ (transition K) n)).trans
        ((inclusion_augmentation (stage K n).augmentation).trans (Category.comp_id _).symm))

/-- The canonical comparison to the original input, not an arbitrary quasi-isomorphism. -/
def augmentation (K : ResolutionComplex R) : replacement K ⟶ K :=
  colimit.desc (diagram K) (augmentationCocone K)

theorem stage_augmentation (K : ResolutionComplex R) (n : ℕ) :
    colimit.ι (diagram K) n ≫ augmentation K = (stage K n).augmentation :=
  colimit.ι_desc _ _

/-- Stage zero and every successor are computed by the actual attachment. -/
theorem stage_zero (K : ResolutionComplex R) : stage K 0 = seed K := rfl

theorem stage_succ (K : ResolutionComplex R) (s : ℕ) :
    stage K (s + 1) = (stage K s).next := rfl

theorem transition_f (K : ResolutionComplex R) (s : ℕ) (n : ℤ) :
    (transition K s).f n =
      (biprod.inl : (stage K s).complex.X n ⟶
        nextTerm (stage K s).augmentation n) := rfl

theorem transition_augmentation (K : ResolutionComplex R) (s : ℕ) :
    transition K s ≫ (stage K (s + 1)).augmentation = (stage K s).augmentation :=
  inclusion_augmentation _

/-- The canonical map of each displayed stage into the resolution. -/
def stageMap (K : ResolutionComplex R) (s : ℕ) : (stage K s).complex ⟶ replacement K :=
  colimit.ι (diagram K) s

theorem stageMap_augmentation (K : ResolutionComplex R) (s : ℕ) :
    stageMap K s ≫ augmentation K = (stage K s).augmentation :=
  stage_augmentation K s

theorem transition_stageMap (K : ResolutionComplex R) (s : ℕ) :
    transition K s ≫ stageMap K (s + 1) = stageMap K s := by
  rw [← Functor.ofSequence_map_homOfLE_succ (transition K) s]
  exact colimit.w (diagram K) (homOfLE (s.le_add_right 1))

/-- A specified attached generator, mapped into the countable colimit. -/
def resolutionGenerator (K : ResolutionComplex R) (s : ℕ) (n : ℤ)
    (a : Shrink.{u} (Label (stage K s).augmentation n)) :
    ((replacement K).X n).obj
      (op ((equivShrink.{u} (Label (stage K s).augmentation n)).symm a).1) :=
  ((stageMap K (s + 1)).f n).app _
    ((biprod.inr : freeCells (stage K s).augmentation n ⟶
      nextTerm (stage K s).augmentation n).app _
        (generator (stage K s).augmentation n a))

theorem resolutionGenerator_augmentation (K : ResolutionComplex R) (s : ℕ) (n : ℤ)
    (a : Shrink.{u} (Label (stage K s).augmentation n)) :
    ((augmentation K).f n).app _ (resolutionGenerator K s n a) =
      ((equivShrink.{u} (Label (stage K s).augmentation n)).symm a).2.x := by
  change (((stageMap K (s + 1) ≫ augmentation K).f n).app _) _ = _
  rw [stageMap_augmentation]
  exact augmentation_generator (stage K s).augmentation n a

set_option backward.isDefEq.respectTransparency false in
theorem resolutionGenerator_d (K : ResolutionComplex R) (s : ℕ) (n : ℤ)
    (a : Shrink.{u} (Label (stage K s).augmentation n)) :
    ((replacement K).d n (n + 1)).app _ (resolutionGenerator K s n a) =
      ((stageMap K s).f (n + 1)).app _
        ((equivShrink.{u} (Label (stage K s).augmentation n)).symm a).2.y := by
  change ((((stageMap K (s + 1)).f n ≫ (replacement K).d n (n + 1)).app _) _) = _
  rw [(stageMap K (s + 1)).comm]
  have hd : (stage K (s + 1)).complex.d n (n + 1) =
      nextDifferential (stage K s).augmentation n := by
    change (nextComplex (stage K s).augmentation).d n (n + 1) = _
    simp only [nextComplex, CochainComplex.of_d]
  rw [hd]
  change ((stageMap K (s + 1)).f (n + 1)).app _
    (((biprod.inr : freeCells (stage K s).augmentation n ⟶
      nextTerm (stage K s).augmentation n) ≫
        nextDifferential (stage K s).augmentation n).app _
          (generator (stage K s).augmentation n a)) = _
  rw [differential_generator]
  change (((transition K s ≫ stageMap K (s + 1)).f (n + 1)).app _) _ = _
  rw [transition_stageMap]

set_option backward.isDefEq.respectTransparency false in
/-- Every compatible local boundary pair is filled in the displayed cell colimit. -/
theorem augmentation_lift_pair (K : ResolutionComplex R) (n : ℤ) (U : Cᵒᵖ)
    (x : (K.X n).obj U) (y : ((replacement K).X (n + 1)).obj U)
    (hxy : (K.d n (n + 1)).app U x = ((augmentation K).f (n + 1)).app U y)
    (hy : ((replacement K).d (n + 1) ((n + 1) + 1)).app U y = 0) :
    ∃ z : ((replacement K).X n).obj U,
      ((augmentation K).f n).app U z = x ∧
        ((replacement K).d n (n + 1)).app U z = y := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} (R.obj U))) :=
    by
      letI : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
        preservesSmallestFilteredColimits_of_preservesFilteredColimits _
      letI : PreservesColimitsOfSize.{0, 0}
          (forget₂ (ModuleCat.{u} (R.obj U)) AddCommGrpCat.{u}) :=
        ModuleCat.forget₂PreservesColimitsOfSize.{u, r, 0, 0} (R.obj U)
      change PreservesFilteredColimitsOfSize.{0, 0}
        (forget₂ (ModuleCat.{u} (R.obj U)) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u})
      exact Limits.comp_preservesFilteredColimits _ _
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
  let c : Cell (stage K t).augmentation n U.unop :=
    { x := x, y := yt, dx := hxy.trans hyt_aug.symm, dy := hyt_d }
  obtain ⟨zt, hzt_aug, hzt_d⟩ := nextAugmentation_lift_pair (stage K t).augmentation n U c
  refine ⟨((colimit.ι (diagram K) (t + 1)).f n).app U zt, ?_, ?_⟩
  · change (((colimit.ι (diagram K) (t + 1) ≫ augmentation K).f n).app U) zt = x
    rw [stage_augmentation]
    exact hzt_aug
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
    have hz := hzt_d
    change (nextDifferential (stage K t).augmentation n).app U zt =
      ((transition K t).f (n + 1)).app U yt at hz
    rw [hz]
    change (((transition K t ≫ colimit.ι (diagram K) (t + 1)).f (n + 1)).app U) yt = y
    rw [← Functor.ofSequence_map_homOfLE_succ (transition K) t]
    exact (congrArg (fun b : (stage K t).complex ⟶ replacement K =>
      (b.f (n + 1)).app U yt) (colimit.w (diagram K) (homOfLE (t.le_add_right 1)))).trans hyt

set_option backward.isDefEq.respectTransparency false in
/-- Every target cycle is added at stage1; every source cycle in the kernel
of augmentation is killed by its displayed (boundary,cycle) cell at the next
stage. Filtered colimits of modules are exact, degree by degree. -/
theorem augmentation_quasiIso (K : ResolutionComplex R) : QuasiIso (augmentation K) := by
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

end PresheafOfModules.RepresentedCell
