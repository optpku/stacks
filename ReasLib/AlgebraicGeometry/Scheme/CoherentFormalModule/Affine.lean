module

public import ReasLib.CategoryTheory.InverseSystem.Sequential.FGModuleCat
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.RingTheory.AdicCompletion.Finite
public import ReasLib.RingTheory.AdicCompletion.InverseSystem
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Noetherian

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommRing A]

/-- A sequential inverse system of finite `A`-modules is an affine coherent formal module system
along `I` if its stage `n` is annihilated by `I ^ n` and its successor map induces a bijection
from the quotient of stage `n + 1` by `I ^ n` onto stage `n`. -/
def IsAffineCoherentFormalModuleSystem (I : Ideal A) :
    ObjectProperty (SequentialInverseSystem (FGModuleCat A)) :=
  fun F ↦
    (∀ n : ℕ,
      I ^ n • (⊤ : Submodule A (F.stageModule n)) = ⊥) ∧
    ∀ n : ℕ,
      ∃ hquot :
          I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))) ≤ (F.stepLinearMap n).ker,
        Function.Bijective
          (Submodule.liftQ
            (I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))))
            (F.stepLinearMap n)
            hquot)

/-- The full category of affine coherent formal module systems along an ideal `I` of `A`. -/
abbrev AffineCoherentFormalModules (A : Type u) [CommRing A] (I : Ideal A) :=
  (IsAffineCoherentFormalModuleSystem I).FullSubcategory

/-- A finite-module inverse system is an affine coherent formal module system exactly when its
stages are annihilated by the corresponding powers of `I` and its induced successor quotient maps
are bijective. -/
theorem isAffineCoherentFormalModuleSystem_iff {I : Ideal A}
    (F : SequentialInverseSystem (FGModuleCat A)) :
    IsAffineCoherentFormalModuleSystem I F ↔
      (∀ n : ℕ,
        I ^ n • (⊤ : Submodule A (F.stageModule n)) = ⊥) ∧
      ∀ n : ℕ,
        ∃ hquot :
            I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))) ≤ (F.stepLinearMap n).ker,
          Function.Bijective
            (Submodule.liftQ
              (I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))))
              (F.stepLinearMap n)
              hquot) := Iff.rfl

namespace AffineCoherentFormalModules

/-- The inverse limit of the finite-module stages of an affine coherent formal module system. -/
noncomputable abbrev limitModule (F : AffineCoherentFormalModules A I) : ModuleCat A :=
  limit (F.obj ⋙ forget₂ (FGModuleCat A) (ModuleCat A))

/-- The finite completed module attached to an affine coherent formal module system. -/
noncomputable def completedModule [IsNoetherianRing A] (I : Ideal A)
    (F : AffineCoherentFormalModules A I) : FGModuleCat (AdicCompletion I A) :=
  ⟨ModuleCat.of (AdicCompletion I A) (AdicCompletion I (limitModule F)), by sorry⟩

variable [IsNoetherianRing A]

/-- The map on completed inverse limits induced by a morphism of affine formal modules. -/
noncomputable def completedModuleMap (I : Ideal A)
    {F G : AffineCoherentFormalModules A I} (f : F ⟶ G) :
    completedModule I F ⟶ completedModule I G :=
  ObjectProperty.homMk <|
    ModuleCat.ofHom
      (AdicCompletion.map I
        (ModuleCat.homEquiv
          (limMap (Functor.whiskerRight f.hom
            (forget₂ (FGModuleCat A) (ModuleCat A))))))

/-- The canonical functor sending an affine formal module system to its completed inverse limit. -/
noncomputable def completionFunctor (I : Ideal A) :
    AffineCoherentFormalModules A I ⥤ FGModuleCat (AdicCompletion I A) where
  obj F := completedModule I F
  map f := completedModuleMap I f
  map_id := by
    intro F
    have ht : limMap (Functor.whiskerRight (𝟙 F : F ⟶ F).hom
        (forget₂ (FGModuleCat A) (ModuleCat A))) = 𝟙 _ := by
      apply limit.hom_ext
      intro i
      simp
    apply FGModuleCat.hom_ext
    change AdicCompletion.map I (ModuleCat.homEquiv _) = LinearMap.id
    rw [ht]
    exact AdicCompletion.map_id I (limitModule F)
  map_comp := by
    intro F G H f g
    have ht : limMap (Functor.whiskerRight (f ≫ g).hom
        (forget₂ (FGModuleCat A) (ModuleCat A))) =
        limMap (Functor.whiskerRight f.hom (forget₂ (FGModuleCat A) (ModuleCat A))) ≫
        limMap (Functor.whiskerRight g.hom (forget₂ (FGModuleCat A) (ModuleCat A))) := by
      apply limit.hom_ext
      intro i
      simp [Category.assoc]
    apply FGModuleCat.hom_ext
    change AdicCompletion.map I _ =
      (AdicCompletion.map I _).comp (AdicCompletion.map I _)
    rw [AdicCompletion.map_comp]
    exact congrArg (AdicCompletion.map I) (congrArg ModuleCat.Hom.hom ht)

@[simp]
theorem completionFunctor_obj (I : Ideal A)
    (F : AffineCoherentFormalModules A I) :
    (completionFunctor I).obj F = completedModule I F :=
  rfl

@[simp]
theorem completionFunctor_map (I : Ideal A)
    {F G : AffineCoherentFormalModules A I} (f : F ⟶ G) :
    (completionFunctor I).map f = completedModuleMap I f :=
  rfl

/-- Restrict a completed-ring module along the canonical map from the original ring.
This action is local to the truncation construction. -/
@[implicit_reducible]
noncomputable def truncationModule (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) : Module A M :=
  Module.compHom M (algebraMap A (AdicCompletion I A))

attribute [local instance] truncationModule

omit [IsNoetherianRing A] in
/-- The restricted action is compatible with the completed-ring action. -/
theorem truncationScalarTower (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    IsScalarTower A (AdicCompletion I A) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

attribute [local instance] truncationScalarTower

omit [IsNoetherianRing A] in
/-- For a finitely generated ideal, a finite module over the completed ring has finite
reductions over the original ring. This does not require the completed ring to be finite
over the original ring. -/
theorem truncationStage_finite (I : Ideal A) (hI : I.FG)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) :
    Module.Finite A (M ⧸ I ^ n • (⊤ : Submodule A M)) := by
  classical
  let Q : Submodule A M := I ^ n • ⊤
  have hreplace : ∀ (b : AdicCompletion I A) (x : M),
      ∃ a : A, Q.mkQ (b • x) = a • Q.mkQ x := by
    intro b x
    obtain ⟨a, ha⟩ := (I ^ n • (⊤ : Submodule A A)).mkQ_surjective
      (AdicCompletion.eval I A n b)
    have hb : b - algebraMap A (AdicCompletion I A) a ∈
        I ^ n • (⊤ : Submodule A (AdicCompletion I A)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := I) (M := A) hI]
      change AdicCompletion.eval I A n (b - AdicCompletion.of I A a) = 0
      rw [map_sub, AdicCompletion.eval_of, sub_eq_zero]
      exact ha.symm
    have hbx : (b - algebraMap A (AdicCompletion I A) a) • x ∈ Q := by
      refine Submodule.smul_induction_on hb (fun r hr z _ ↦ ?_)
        (fun z w hz hw ↦ ?_)
      · rw [smul_assoc]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · simpa only [add_smul] using Q.add_mem hz hw
    refine ⟨a, ?_⟩
    rw [← Q.mkQ.map_smul]
    apply (Submodule.Quotient.eq Q).mpr
    simpa only [sub_smul, algebraMap_smul] using hbx
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := AdicCompletion I A) (M := M)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range (fun i : Fin d ↦ Q.mkQ (s i)), Set.finite_range _, ?_⟩
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective q
  have hx : x ∈ Submodule.span (AdicCompletion I A) (Set.range s) := by
    rw [hs]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact (Submodule.span A _).zero_mem
  | add x y hx hy hqx hqy =>
      simpa only [map_add] using
        (Submodule.span A _).add_mem (hqx Submodule.mem_top) (hqy Submodule.mem_top)
  | smul b x hx hqx =>
      obtain ⟨a, ha⟩ := hreplace b x
      rw [ha]
      exact (Submodule.span A _).smul_mem a (hqx Submodule.mem_top)

/-- The `n`th truncation of a finite completed-ring module, including the zero stage. -/
noncomputable def truncationStage (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) : FGModuleCat A :=
  ⟨ModuleCat.of A (M ⧸ I ^ n • (⊤ : Submodule A M)),
    truncationStage_finite I (IsNoetherian.noetherian I) M n⟩

/-- The explicit quotient tower of a finite completed-ring module. -/
noncomputable def truncationSystem (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) : SequentialInverseSystem (FGModuleCat A) where
  obj i := truncationStage I M i.unop
  map {i j} f := ObjectProperty.homMk <| ModuleCat.ofHom
    (AdicCompletion.transitionMap I M (leOfHom f.unop))
  map_id := by
    intro i
    apply FGModuleCat.hom_ext
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl
  map_comp := by
    intro i j k f g
    apply FGModuleCat.hom_ext
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl

/-- The explicit quotient tower has the annihilation and successive quotient properties
in the definition of an affine coherent formal module system. -/
theorem truncationSystem_isAffineCoherentFormalModuleSystem (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) :
    IsAffineCoherentFormalModuleSystem I (truncationSystem I M) := by
  constructor
  · intro n
    change I ^ n • (⊤ : Submodule A (M ⧸ I ^ n • (⊤ : Submodule A M))) = ⊥
    rw [← (I ^ n • (⊤ : Submodule A M)).range_mkQ,
      ← Submodule.map_top, ← Submodule.map_smul'', Submodule.mkQ_map_self]
  · intro n
    let p : Submodule A M := I ^ (n + 1) • ⊤
    let q : Submodule A M := I ^ n • ⊤
    have hpq : p ≤ q := Submodule.pow_smul_top_le I M n.le_succ
    have hker : LinearMap.ker (Submodule.factor hpq) =
        I ^ n • (⊤ : Submodule A (M ⧸ p)) := by
      rw [Submodule.factor, Submodule.ker_mapQ, Submodule.comap_id]
      change (I ^ n • (⊤ : Submodule A M)).map p.mkQ = _
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    change ∃ hquot : I ^ n • (⊤ : Submodule A (M ⧸ p)) ≤
        LinearMap.ker (Submodule.factor hpq),
      Function.Bijective ((I ^ n • (⊤ : Submodule A (M ⧸ p))).liftQ
        (Submodule.factor hpq) hquot)
    refine ⟨hker.ge, ?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      exact Submodule.ker_liftQ_eq_bot' _ _ hker.symm
    · intro y
      obtain ⟨x, hx⟩ := Submodule.factor_surjective hpq y
      exact ⟨Submodule.Quotient.mk x, hx⟩

/-- A completed-ring linear map acts on each truncation by its induced quotient map. -/
noncomputable def truncationSystemMap (I : Ideal A)
    {M N : FGModuleCat (AdicCompletion I A)} (f : M ⟶ N) :
    truncationSystem I M ⟶ truncationSystem I N where
  app i := ObjectProperty.homMk <| ModuleCat.ofHom
    (((f.hom.hom.restrictScalars A).reduceModIdeal (I ^ i.unop)).restrictScalars A)
  naturality := by
    intro i j g
    apply FGModuleCat.hom_ext
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl

/-- Truncation sends a finite module `M` over the completed ring to `(M / IⁿM)ₙ`;
its transition maps and its action on morphisms are the actual quotient maps. -/
noncomputable def truncationFunctor (I : Ideal A) :
    FGModuleCat (AdicCompletion I A) ⥤ AffineCoherentFormalModules A I where
  obj M := ⟨truncationSystem I M, truncationSystem_isAffineCoherentFormalModuleSystem I M⟩
  map f := ObjectProperty.homMk (truncationSystemMap I f)
  map_id := by
    intro M
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext i
    apply FGModuleCat.hom_ext
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl
  map_comp := by
    intro M N P f g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext i
    apply FGModuleCat.hom_ext
    ext x
    induction x using Submodule.Quotient.induction_on
    rfl

@[simp]
theorem truncationFunctor_obj_stage (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) :
    ((truncationFunctor I).obj M).obj.obj (op n) = truncationStage I M n := rfl

/-- The underlying module at stage `n` is definitionally the ideal-power quotient. -/
@[simp]
theorem truncationFunctor_obj_stageModule (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) :
    ((truncationFunctor I).obj M).obj.stageModule n =
      (M ⧸ I ^ n • (⊤ : Submodule A M)) := rfl

/-- Truncation acts on a quotient representative by applying the original linear map. -/
@[simp]
theorem truncationFunctor_map_mk (I : Ideal A)
    {M N : FGModuleCat (AdicCompletion I A)} (f : M ⟶ N) (n : ℕ) (x : M) :
    ((((truncationFunctor I).map f).hom.app (op n)).hom.hom)
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.hom.hom x) := rfl

/-- A transition in the truncation tower sends the class of `x` to the class of `x`. -/
@[simp]
theorem truncationSystem_transitionMap_mk (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) {m n : ℕ} (h : m ≤ n) (x : M) :
    ((truncationSystem I M).transitionMap h).hom.hom
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := rfl

/-- The underlying module-valued diagram. -/
abbrev moduleSystem (F : AffineCoherentFormalModules A I) : ℕᵒᵖ ⥤ ModuleCat A :=
  F.obj ⋙ forget₂ (FGModuleCat A) (ModuleCat A)

omit [IsNoetherianRing A] in
/-- Surjectivity used for recursive lifting comes directly from the defining quotient
bijection, not from an admitted equivalence or limit comparison. -/
theorem step_surjective (F : AffineCoherentFormalModules A I) (n : ℕ) :
    Function.Surjective (F.obj.stepLinearMap n) := by
  obtain ⟨h, hh⟩ := F.property.2 n
  intro x
  obtain ⟨q, hq⟩ := hh.surjective x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨y, hq⟩

/-- Coordinates of a lift of an element at stage `n`: project below `n`, and lift
through the proved surjective successor maps above `n`. -/
noncomputable def liftStage (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) : (m : ℕ) → F.obj.stageModule m
  | 0 => (F.obj.transitionMap (Nat.zero_le n)).hom.hom x
  | k + 1 => if h : k + 1 ≤ n then (F.obj.transitionMap h).hom.hom x
    else Function.surjInv (step_surjective F k) (liftStage F n x k)

/-- Below the prescribed coordinate the lift is the original transition. -/
theorem liftStage_of_le (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) (m : ℕ) (h : m ≤ n) :
    liftStage F n x m = (F.obj.transitionMap h).hom.hom x := by
  cases m with
  | zero => rfl
  | succ k => simp only [liftStage, dif_pos h]

/-- Adjacent coordinates of the recursive lift are compatible. -/
theorem liftStage_step (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) (k : ℕ) :
    F.obj.stepLinearMap k (liftStage F n x (k + 1)) = liftStage F n x k := by
  by_cases h : k + 1 ≤ n
  · rw [liftStage_of_le F n x (k + 1) h,
      liftStage_of_le F n x k (Nat.le_trans k.le_succ h)]
    have hm := F.obj.map_comp (homOfLE h).op (homOfLE k.le_succ).op
    exact (congrArg (fun f ↦ f.hom.hom x) hm).symm
  · simp only [liftStage, dif_neg h]
    exact Function.surjInv_eq (step_surjective F k) _

/-- The recursive lifts form a natural family; this supplies the actual limit element. -/
noncomputable def liftFamily (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) :
    (Functor.const ℕᵒᵖ).obj PUnit ⟶ moduleSystem F ⋙ forget (ModuleCat A) :=
  NatTrans.ofOpSequence (fun m ↦ ↾fun _ ↦ liftStage F n x m) (by
    intro m
    ext _
    exact (liftStage_step F n x m).symm)

/-- A section of the stage projection, with an explicit compatible family. -/
noncomputable def liftToLimit (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) : limitModule F :=
  (Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat A)) (limit.isLimit (moduleSystem F)))).symm
      ⟨fun i ↦ liftStage F n x i.unop, fun {i j} f ↦ by
        exact ((liftFamily F n x).naturality_apply f PUnit.unit).symm⟩

/-- Evaluation of the constructed lift at its prescribed coordinate. -/
theorem liftToLimit_projection (F : AffineCoherentFormalModules A I) (n : ℕ)
    (x : F.obj.stageModule n) :
    (limit.π (moduleSystem F) (op n)).hom (liftToLimit F n x) = x := by
  change ((forget (ModuleCat A)).mapCone (limit.cone (moduleSystem F))).π.app _ _ = x
  rw [liftToLimit, Types.isLimitEquivSections_symm_apply]
  change liftStage F n x n = x
  rw [liftStage_of_le F n x n le_rfl]
  have hi := F.obj.map_id (op n)
  exact congrArg (fun f ↦ f.hom.hom x) hi

/-- Descend a linear map to a module annihilated by an ideal power. -/
noncomputable def annihilatedLift {L N : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup N] [Module A N] (I : Ideal A) (n : ℕ)
    (f : L →ₗ[A] N) (hN : I ^ n • (⊤ : Submodule A N) = ⊥) :
    (L ⧸ I ^ n • (⊤ : Submodule A L)) →ₗ[A] N :=
  (I ^ n • (⊤ : Submodule A L)).liftQ f (by
    apply Submodule.smul_le.mpr
    intro r hr x _
    change f (r • x) = 0
    rw [map_smul]
    exact (Submodule.mem_bot A).mp
      (hN ▸ Submodule.smul_mem_smul hr (Submodule.mem_top : f x ∈ ⊤)))

/-- Evaluate a completed limit at the original `n`th stage: descend the limit
projection and evaluate its completion coordinate. -/
noncomputable def completedProjection (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) :
    AdicCompletion I (limitModule F) →ₗ[A] F.obj.stageModule n :=
  (annihilatedLift I n (limit.π (moduleSystem F) (op n)).hom (F.property.1 n)).comp
    (AdicCompletion.eval I (limitModule F) n)

/-- The stage comparison descends the preceding explicit completed projection. -/
noncomputable def unitStageHom (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) :
    (AdicCompletion I (limitModule F) ⧸
      I ^ n • (⊤ : Submodule A (AdicCompletion I (limitModule F)))) →ₗ[A]
      F.obj.stageModule n :=
  annihilatedLift I n (completedProjection I F n) (F.property.1 n)

/-- The inverse comparison is the quotient class of the completed recursive lift. -/
noncomputable def unitStageInv (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) (x : F.obj.stageModule n) :
    AdicCompletion I (limitModule F) ⧸
      I ^ n • (⊤ : Submodule A (AdicCompletion I (limitModule F))) :=
  Submodule.Quotient.mk (AdicCompletion.of I (limitModule F) (liftToLimit F n x))

set_option backward.isDefEq.respectTransparency false in
/-- The positive indices included in the ordinary sequential indices. -/
abbrev positiveIndex : OrderDual ℕ+ ⥤ ℕᵒᵖ where
  obj i := op i.ofDual.val
  map {i j} f := (homOfLE (show j.ofDual.val ≤ i.ofDual.val from leOfHom f)).op

set_option backward.isDefEq.respectTransparency false in
/-- The module diagram restricted to the positive stages. -/
abbrev positiveSystem (F : AffineCoherentFormalModules A I) :=
  positiveIndex ⋙ moduleSystem F

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the canonical limit cone to the positive stages. -/
noncomputable abbrev positiveCone (F : AffineCoherentFormalModules A I) :
    Cone (positiveSystem F) := (limit.cone (moduleSystem F)).whisker positiveIndex

set_option backward.isDefEq.respectTransparency false in
/-- Extend a positive-stage cone by projecting its next coordinate to each ordinary stage. -/
noncomputable def extendCone (F : AffineCoherentFormalModules A I)
    (s : Cone (positiveSystem F)) : Cone (moduleSystem F) where
  pt := s.pt
  π :=
    { app i := s.π.app (OrderDual.toDual i.unop.succPNat) ≫
        (moduleSystem F).map (homOfLE i.unop.le_succ).op
      naturality := by
        intro i j f
        change (𝟙 s.pt) ≫ s.π.app (OrderDual.toDual j.unop.succPNat) ≫
          (moduleSystem F).map (homOfLE j.unop.le_succ).op =
          (s.π.app (OrderDual.toDual i.unop.succPNat) ≫
          (moduleSystem F).map (homOfLE i.unop.le_succ).op) ≫ (moduleSystem F).map f
        rw [Category.id_comp, Category.assoc]
        rw [← Functor.map_comp]
        have h : j.unop.succPNat ≤ i.unop.succPNat := Nat.succPNat_mono (leOfHom f.unop)
        rw [← s.w (homOfLE h : OrderDual.toDual i.unop.succPNat ⟶
          OrderDual.toDual j.unop.succPNat), Category.assoc]
        change _ ≫ (moduleSystem F).map _ ≫ (moduleSystem F).map _ = _
        rw [← Functor.map_comp]
        rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Restricting to the positive stages preserves the limit, with an explicit extension of cones. -/
noncomputable def positiveConeIsLimit (F : AffineCoherentFormalModules A I) :
    IsLimit (positiveCone F) where
  lift s := limit.lift (moduleSystem F) (extendCone F s)
  fac s j := by
    change limit.lift (moduleSystem F) (extendCone F s) ≫
      limit.π (moduleSystem F) (op j.ofDual.val) = s.π.app j
    rw [limit.lift_π]
    exact s.w (homOfLE (show j.ofDual ≤ j.ofDual.val.succPNat from
      Nat.le_succ j.ofDual.val))
  uniq s m hm := by
    apply limit.hom_ext (F := moduleSystem F)
    intro i
    rw [limit.lift_π]
    change m ≫ limit.π (moduleSystem F) i = s.π.app _ ≫ _
    rw [← limit.w (moduleSystem F) (homOfLE i.unop.le_succ).op,
      ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ (moduleSystem F).map (homOfLE i.unop.le_succ).op)
      (hm (OrderDual.toDual i.unop.succPNat))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of ordinary and positive module limits. -/
noncomputable def positiveLimitIso (F : AffineCoherentFormalModules A I) :
    limitModule F ≅ limit (positiveSystem F) :=
  (positiveConeIsLimit F).conePointUniqueUpToIso (limit.isLimit _)

omit [IsNoetherianRing A] in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison preserves each positive coordinate. -/
theorem positiveLimitIso_projection (F : AffineCoherentFormalModules A I) (n : ℕ+) :
    (positiveLimitIso F).hom ≫ limit.π (positiveSystem F) (OrderDual.toDual n) =
      limit.π (moduleSystem F) (op n.val) := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ _


omit [IsNoetherianRing A] in
set_option backward.isDefEq.respectTransparency false in
/-- The successor kernel is exactly the prescribed ideal-power submodule. -/
theorem step_kernel (F : AffineCoherentFormalModules A I) (n : ℕ) :
    (F.obj.stepLinearMap n).ker = I ^ n • (⊤ : Submodule A (F.obj.stageModule (n + 1))) := by
  obtain ⟨h, hh⟩ := F.property.2 n
  ext x
  constructor
  · intro hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hh.injective
    simpa using hx
  · exact fun hx ↦ h hx

omit [IsNoetherianRing A] in
set_option backward.isDefEq.respectTransparency false in
/-- A linear map carries an ideal multiple into the same ideal multiple. -/
theorem linearMap_mem_smul {L N : Type u} [AddCommGroup L] [Module A L]
    [AddCommGroup N] [Module A N] (J : Ideal A) (f : L →ₗ[A] N)
    {x : L} (hx : x ∈ J • (⊤ : Submodule A L)) :
    f x ∈ J • (⊤ : Submodule A N) := by
  exact Submodule.smul_induction_on hx (fun r hr y _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top) (fun x y hx hy ↦ by
    rw [map_add]
    exact Submodule.add_mem _ hx hy)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the ordinary stage projection, transported from the positive-system quotient theorem. -/
theorem limitProjection_kernel (F : AffineCoherentFormalModules A I) (n : ℕ) :
    (limit.π (moduleSystem F) (op n)).hom.ker =
      I ^ n • (⊤ : Submodule A (limitModule F)) := by
  classical
  apply le_antisymm
  · intro x hx
    by_cases hn : n = 0
    · subst n
      simp
    let p : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    have hp := PNatInverseSystem.limitProjectionQuotient_bijective_of_successiveIdealPowerQuotients
      (positiveSystem F) I (IsNoetherian.noetherian I)
      (fun n ↦ step_surjective F n.val) (fun n ↦ step_kernel F n.val) p
    let e := (positiveLimitIso F).toLinearEquiv
    have hx' : (limit.π (positiveSystem F) (OrderDual.toDual p)).hom (e x) = 0 := by
      change ((positiveLimitIso F).hom ≫ limit.π (positiveSystem F)
        (OrderDual.toDual p)).hom x = 0
      rw [positiveLimitIso_projection]
      exact hx
    have he : e x ∈ I ^ n • (⊤ : Submodule A (limit (positiveSystem F) : ModuleCat A)) := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      apply hp.injective
      simpa only [PNatInverseSystem.limitProjectionQuotient, Submodule.liftQ_apply,
        Submodule.mkQ_apply, map_zero] using hx'
    have he' := linearMap_mem_smul (I ^ n) e.symm.toLinearMap he
    change e.symm (e x) ∈ _ at he'
    simpa only [LinearEquiv.symm_apply_apply] using he'
  · apply Submodule.smul_le.mpr
    intro r hr x _
    change (limit.π (moduleSystem F) (op n)).hom (r • x) = 0
    rw [map_smul]
    have hz : r • (limit.π (moduleSystem F) (op n)).hom x ∈
        I ^ n • (⊤ : Submodule A (F.obj.stageModule n)) :=
      Submodule.smul_mem_smul hr Submodule.mem_top
    rw [F.property.1 n] at hz
    exact hz

set_option backward.isDefEq.respectTransparency false in
/-- The quotient class of a lift is independent of its recursive preimages. This is
the kernel identification for the projection of the completed inverse limit. -/
theorem unitStage_leftInverse (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) :
    Function.LeftInverse (unitStageInv I F n) (unitStageHom I F n) := by
  have hi : Function.Injective (annihilatedLift I n
      (limit.π (moduleSystem F) (op n)).hom (F.property.1 n)) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.ker_liftQ_eq_bot
    exact (limitProjection_kernel F n).le
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    change Submodule.Quotient.mk (AdicCompletion.of I _
      (liftToLimit F n (completedProjection I F n x))) =
      (Submodule.Quotient.mk x : AdicCompletion I (limitModule F) ⧸ _)
    apply (Submodule.Quotient.eq _).mpr
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian I)]
    change AdicCompletion.eval I (limitModule F) n
      (AdicCompletion.of I _ (liftToLimit F n (completedProjection I F n x)) - x) = 0
    apply hi
    rw [map_zero, map_sub, AdicCompletion.eval_of, map_sub]
    apply sub_eq_zero.mpr
    exact liftToLimit_projection F n (completedProjection I F n x)

/-- The recursive lift recovers its prescribed coordinate. -/
theorem unitStage_rightInverse (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) :
    Function.RightInverse (unitStageInv I F n) (unitStageHom I F n) := by
  intro x
  change annihilatedLift I n (limit.π (moduleSystem F) (op n)).hom (F.property.1 n)
    (AdicCompletion.eval I (limitModule F) n
      (AdicCompletion.of I _ (liftToLimit F n x))) = x
  rw [AdicCompletion.eval_of]
  exact liftToLimit_projection F n x

/-- Any compatible lift with the prescribed coordinate gives the same comparison class. -/
theorem unitStageInv_eq_mk_of_projection (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) (x : F.obj.stageModule n)
    (y : limitModule F) (hy : (limit.π (moduleSystem F) (op n)).hom y = x) :
    unitStageInv I F n x = Submodule.Quotient.mk (AdicCompletion.of I (limitModule F) y) := by
  have h : unitStageHom I F n
      (Submodule.Quotient.mk (AdicCompletion.of I (limitModule F) y)) = x := by
    change annihilatedLift I n (limit.π (moduleSystem F) (op n)).hom (F.property.1 n)
      (AdicCompletion.eval I (limitModule F) n (AdicCompletion.of I (limitModule F) y)) = x
    rw [AdicCompletion.eval_of]
    exact hy
  rw [← h]
  exact unitStage_leftInverse I F n _

/-- The explicit linear equivalence from a completed-limit quotient to the original stage. -/
noncomputable def unitStageEquiv (I : Ideal A)
    (F : AffineCoherentFormalModules A I) (n : ℕ) :
    ((truncationFunctor I).obj (completedModule I F)).obj.stageModule n ≃ₗ[A]
      F.obj.stageModule n :=
  { unitStageHom I F n with
    invFun := unitStageInv I F n
    left_inv := unitStage_leftInverse I F n
    right_inv := unitStage_rightInverse I F n }

omit [IsNoetherianRing A] in
/-- The completed projection commutes with all transition maps. -/
theorem completedProjection_transition (I : Ideal A)
    (F : AffineCoherentFormalModules A I) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I (limitModule F)) :
    (F.obj.transitionMap h).hom.hom (completedProjection I F n x) =
      completedProjection I F m x := by
  change (F.obj.transitionMap h).hom.hom
    (annihilatedLift I n (limit.π (moduleSystem F) (op n)).hom (F.property.1 n)
      (x.val n)) =
    annihilatedLift I m (limit.π (moduleSystem F) (op m)).hom (F.property.1 m) (x.val m)
  rw [← x.property h]
  generalize x.val n = q
  induction q using Submodule.Quotient.induction_on with
  | _ y =>
      change (limit.π (moduleSystem F) (op n) ≫
        (moduleSystem F).map (homOfLE h).op).hom y =
          (limit.π (moduleSystem F) (op m)).hom y
      rw [limit.w]

/-- The completed projection is natural in the formal module system. -/
theorem completedProjection_naturality (I : Ideal A)
    {F G : AffineCoherentFormalModules A I} (f : F ⟶ G) (n : ℕ)
    (x : AdicCompletion I (limitModule F)) :
    completedProjection I G n ((completedModuleMap I f).hom.hom x) =
      (f.hom.app (op n)).hom.hom (completedProjection I F n x) := by
  change annihilatedLift I n (limit.π (moduleSystem G) (op n)).hom (G.property.1 n)
    ((AdicCompletion.map I _ x).val n) =
    (f.hom.app (op n)).hom.hom
      (annihilatedLift I n (limit.π (moduleSystem F) (op n)).hom (F.property.1 n) (x.val n))
  rw [AdicCompletion.map_val_apply]
  generalize x.val n = q
  induction q using Submodule.Quotient.induction_on with
  | _ y =>
      change (limMap (Functor.whiskerRight f.hom
        (forget₂ (FGModuleCat A) (ModuleCat A))) ≫
          limit.π (moduleSystem G) (op n)).hom y =
        (limit.π (moduleSystem F) (op n) ≫ (f.hom.app (op n)).hom).hom y
      rw [limMap_π]
      rfl

/-- Stagewise explicit comparisons assemble to an isomorphism of systems. -/
noncomputable def unitSystemIso (I : Ideal A) (F : AffineCoherentFormalModules A I) :
    ((completionFunctor I ⋙ truncationFunctor I).obj F) ≅ F :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun i ↦ (unitStageEquiv I F i.unop).toFGModuleCatIso) (by
      intro i j f
      apply FGModuleCat.hom_ext
      ext q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
          exact (completedProjection_transition I F (leOfHom f.unop) x).symm)

/-- The unit of the explicit equivalence; its inverse is the descended limit projection. -/
noncomputable def completionTruncationUnitIso (I : Ideal A) :
    𝟭 (AffineCoherentFormalModules A I) ≅ completionFunctor I ⋙ truncationFunctor I :=
  (NatIso.ofComponents (unitSystemIso I) (by
    intro F G f
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext i
    apply FGModuleCat.hom_ext
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x => exact completedProjection_naturality I f i.unop x)).symm

/-- Precompleteness is proved independently of Noetherianity of the completion and
independently of any separation or equivalence theorem. -/
theorem completedRingModule_precomplete (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) : IsPrecomplete I M := by
  let J := I.map (algebraMap A (AdicCompletion I A))
  have hc : IsAdicComplete I (AdicCompletion I A) :=
    AdicCompletion.isAdicComplete (IsNoetherian.noetherian I)
  letI : IsPrecomplete J (AdicCompletion I A) :=
    (IsPrecomplete.map_algebraMap_iff (I := I) (S := AdicCompletion I A) (M := AdicCompletion I A)).mpr hc.toIsPrecomplete
  have hm : IsPrecomplete J M := IsPrecomplete.of_finite
  exact (IsPrecomplete.map_algebraMap_iff (I := I) (S := AdicCompletion I A) (M := M)).mp hm

/-- Separation is used only for uniqueness and linearity, never to select a preimage. -/
theorem completedRingModule_hausdorff (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) : IsHausdorff I M := by
  let J := I.map (algebraMap A (AdicCompletion I A))
  letI : IsAdicComplete J (AdicCompletion I A) :=
    (IsAdicComplete.map_algebraMap_iff I (AdicCompletion I A)).mpr
      (AdicCompletion.isAdicComplete (IsNoetherian.noetherian I))
  have hm : IsHausdorff J M := IsHausdorff.of_le_jacobson J M
    (IsAdicComplete.le_jacobson_bot J)
  exact (IsHausdorff.map_algebraMap_iff (I := I) (S := AdicCompletion I A) (M := M)).mp hm

/-- A completion family is evaluated by a preimage under the independently proved
surjection `M → AdicCompletion I M`. It is characterized by all quotient coordinates. -/
noncomputable def finiteCompletionValue (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) : AdicCompletion I M → M :=
  Function.surjInv (AdicCompletion.of_surjective_iff.mpr
    (completedRingModule_precomplete I M))

/-- Every chosen value has exactly the prescribed quotient coordinates. -/
theorem of_finiteCompletionValue (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (x : AdicCompletion I M) :
    AdicCompletion.of I M (finiteCompletionValue I M x) = x :=
  Function.surjInv_eq (AdicCompletion.of_surjective_iff.mpr
    (completedRingModule_precomplete I M)) x

/-- The selected value is the unique element with the prescribed completion family.
Only this uniqueness proof uses separation. -/
theorem finiteCompletionValue_eq_of_of_eq (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (x : AdicCompletion I M) (y : M)
    (hy : AdicCompletion.of I M y = x) : finiteCompletionValue I M x = y := by
  letI : IsHausdorff I M := completedRingModule_hausdorff I M
  apply AdicCompletion.of_injective I M
  rw [of_finiteCompletionValue, hy]

@[simp]
theorem finiteCompletionValue_of (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (y : M) :
    finiteCompletionValue I M (AdicCompletion.of I M y) = y :=
  finiteCompletionValue_eq_of_of_eq I M _ y rfl

/-- The value evaluates at every stage to precisely the input coordinate. -/
theorem finiteCompletionValue_mk (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) (x : AdicCompletion I M) :
    (I ^ n • (⊤ : Submodule A M)).mkQ (finiteCompletionValue I M x) = x.val n := by
  exact congrArg (AdicCompletion.eval I M n) (of_finiteCompletionValue I M x)

/-- Assemble the quotient projections of the limit into a completion family. -/
noncomputable def truncationLimitToCompletion (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) :
    limitModule ((truncationFunctor I).obj M) →ₗ[A] AdicCompletion I M :=
  AdicCompletion.lift I
    (fun n ↦ (limit.π (moduleSystem ((truncationFunctor I).obj M)) (op n)).hom)
    (by
      intro m n h
      exact congrArg ModuleCat.Hom.hom
        (limit.w (moduleSystem ((truncationFunctor I).obj M)) (homOfLE h).op))

/-- The quotient maps form the canonical cone with vertex the original module. -/
noncomputable def truncationCone (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    Cone (moduleSystem ((truncationFunctor I).obj M)) where
  pt := ModuleCat.of A M
  π :=
    { app i := ModuleCat.ofHom (I ^ i.unop • (⊤ : Submodule A M)).mkQ
      naturality := by
        intro i j f
        ext x
        rfl }

/-- The original module maps into the limit by its compatible quotient classes. -/
noncomputable def toTruncationLimit (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) :
    M →ₗ[A] limitModule ((truncationFunctor I).obj M) :=
  (limit.lift _ (truncationCone I M)).hom

omit [IsNoetherianRing A] in
/-- Equality of elements in the chosen module limit is detected by its projections. -/
theorem limitModule_ext (F : AffineCoherentFormalModules A I) {x y : limitModule F}
    (h : ∀ n : ℕ, (limit.π (moduleSystem F) (op n)).hom x =
      (limit.π (moduleSystem F) (op n)).hom y) : x = y := by
  apply (Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat A)) (limit.isLimit (moduleSystem F)))).injective
  apply Subtype.ext
  funext i
  exact h i.unop

/-- The quotient-cone map evaluates on every stage to the quotient class. -/
@[simp]
theorem toTruncationLimit_projection (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (n : ℕ) (x : M) :
    (limit.π (moduleSystem ((truncationFunctor I).obj M)) (op n)).hom
      (toTruncationLimit I M x) = (I ^ n • (⊤ : Submodule A M)).mkQ x := by
  exact congrArg (fun f ↦ f.hom x) (limit.lift_π (truncationCone I M) (op n))

/-- Reading the coordinates of an original element gives its ordinary completion. -/
@[simp]
theorem truncationLimitToCompletion_toTruncationLimit (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) (x : M) :
    truncationLimitToCompletion I M (toTruncationLimit I M x) = AdicCompletion.of I M x := by
  apply AdicCompletion.ext
  intro n
  exact toTruncationLimit_projection I M n x

/-- Evaluating a compatible family in `M` and taking its quotient classes recovers the
whole limit element. Thus the choice in `finiteCompletionValue` loses no coordinates. -/
theorem toTruncationLimit_finiteCompletionValue (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A))
    (x : limitModule ((truncationFunctor I).obj M)) :
    toTruncationLimit I M (finiteCompletionValue I M (truncationLimitToCompletion I M x)) = x := by
  apply limitModule_ext
  intro n
  rw [toTruncationLimit_projection]
  exact finiteCompletionValue_mk I M n (truncationLimitToCompletion I M x)

/-- The limit of the truncation tower is identified with the ordinary completion by
its actual quotient coordinates in both directions. -/
noncomputable def truncationLimitEquiv (I : Ideal A)
    (M : FGModuleCat (AdicCompletion I A)) :
    limitModule ((truncationFunctor I).obj M) ≃ₗ[A] AdicCompletion I M :=
  { truncationLimitToCompletion I M with
    invFun := fun x ↦ toTruncationLimit I M (finiteCompletionValue I M x)
    left_inv := toTruncationLimit_finiteCompletionValue I M
    right_inv := fun x ↦ by
      change truncationLimitToCompletion I M
        (toTruncationLimit I M (finiteCompletionValue I M x)) = x
      rw [truncationLimitToCompletion_toTruncationLimit, of_finiteCompletionValue] }

/-- Explicit inverse of the counit on underlying functions. -/
noncomputable def counitInvLinear (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    M →ₗ[A] AdicCompletion I (limitModule ((truncationFunctor I).obj M)) :=
  (AdicCompletion.of I _).comp (toTruncationLimit I M)

omit [IsNoetherianRing A] in
/-- For any module over the completed ring with its compatible original-ring action,
the ordinary completion map respects completed scalars. This follows by representing each
completed scalar modulo `Iⁿ` by an original-ring scalar. -/
theorem of_completed_smul (I : Ideal A) (hI : I.FG)
    {N : Type u} [AddCommGroup N] [Module A N] [Module (AdicCompletion I A) N]
    [IsScalarTower A (AdicCompletion I A) N] (b : AdicCompletion I A) (x : N) :
    AdicCompletion.of I N (b • x) = b • AdicCompletion.of I N x := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨a, ha⟩ := (I ^ n • (⊤ : Submodule A A)).mkQ_surjective (b.val n)
  have hb : b - algebraMap A (AdicCompletion I A) a ∈
      I ^ n • (⊤ : Submodule A (AdicCompletion I A)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (I := I) (M := A) hI]
    change AdicCompletion.eval I A n (b - AdicCompletion.of I A a) = 0
    rw [map_sub, AdicCompletion.eval_of, sub_eq_zero]
    exact ha.symm
  have hbx : (b - algebraMap A (AdicCompletion I A) a) • x ∈
      I ^ n • (⊤ : Submodule A N) := by
    refine Submodule.smul_induction_on hb (fun r hr z _ ↦ ?_)
      (fun z w hz hw ↦ ?_)
    · rw [smul_assoc]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · simpa only [add_smul] using (I ^ n • (⊤ : Submodule A N)).add_mem hz hw
  change Submodule.Quotient.mk (b • x) =
    (b • AdicCompletion.of I N x).val n
  rw [AdicCompletion.smul_eval, ← ha]
  change Submodule.Quotient.mk (b • x) =
    (Submodule.Quotient.mk (a • x) : N ⧸ I ^ n • (⊤ : Submodule A N))
  apply (Submodule.Quotient.eq _).mpr
  simpa only [sub_smul, algebraMap_smul] using hbx

/-- The canonical map to the completed truncation limit respects completed scalars. -/
theorem counitInvLinear_smul (I : Ideal A) (M : FGModuleCat (AdicCompletion I A))
    (b : AdicCompletion I A) (x : M) :
    counitInvLinear I M (b • x) = b • counitInvLinear I M x := by
  apply (AdicCompletion.congr I (truncationLimitEquiv I M)).injective
  change AdicCompletion.map I (truncationLimitToCompletion I M)
      (AdicCompletion.of I _ (toTruncationLimit I M (b • x))) =
    AdicCompletion.map I (truncationLimitToCompletion I M)
      (b • AdicCompletion.of I _ (toTruncationLimit I M x))
  rw [(AdicCompletion.map I (truncationLimitToCompletion I M)).map_smul,
    AdicCompletion.map_of, AdicCompletion.map_of,
    truncationLimitToCompletion_toTruncationLimit,
    truncationLimitToCompletion_toTruncationLimit,
    of_completed_smul I (IsNoetherian.noetherian I) b x,
    of_completed_smul I (IsNoetherian.noetherian I) b (AdicCompletion.of I M x)]

/-- The counit inverse, using the canonical quotient cone and completion map. -/
noncomputable def counitInv (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    M →ₗ[AdicCompletion I A] AdicCompletion I (limitModule ((truncationFunctor I).obj M)) where
  toFun := counitInvLinear I M
  map_add' := (counitInvLinear I M).map_add
  map_smul' := counitInvLinear_smul I M

/-- Evaluate a completed truncation limit: flatten its completion after mapping the
limit to the completion of `M`, then take the independently constructed value in `M`. -/
noncomputable def counitHomFun (I : Ideal A) (M : FGModuleCat (AdicCompletion I A))
    (x : AdicCompletion I (limitModule ((truncationFunctor I).obj M))) : M :=
  letI := AdicCompletion.isAdicComplete (M := M) (IsNoetherian.noetherian I)
  finiteCompletionValue I M
    ((AdicCompletion.ofLinearEquiv I (AdicCompletion I M)).symm
      (AdicCompletion.map I (truncationLimitToCompletion I M) x))

/-- The explicitly evaluated family and the quotient-cone map are mutually inverse.
The statement also guarantees independence from the preimage in `finiteCompletionValue`. -/
theorem counit_inverse_laws (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    Function.LeftInverse (counitHomFun I M) (counitInv I M) ∧
      Function.RightInverse (counitHomFun I M) (counitInv I M) := by
  letI := AdicCompletion.isAdicComplete (M := M) (IsNoetherian.noetherian I)
  constructor
  · intro x
    change finiteCompletionValue I M
      ((AdicCompletion.ofLinearEquiv I (AdicCompletion I M)).symm
        (AdicCompletion.map I (truncationLimitToCompletion I M)
          (AdicCompletion.of I _ (toTruncationLimit I M x)))) = x
    rw [AdicCompletion.map_of, truncationLimitToCompletion_toTruncationLimit,
      AdicCompletion.ofLinearEquiv_symm_of, finiteCompletionValue_of]
  · intro x
    apply (AdicCompletion.congr I (truncationLimitEquiv I M)).injective
    change AdicCompletion.map I (truncationLimitToCompletion I M)
      (AdicCompletion.of I _ (toTruncationLimit I M (counitHomFun I M x))) =
      AdicCompletion.map I (truncationLimitToCompletion I M) x
    rw [AdicCompletion.map_of, truncationLimitToCompletion_toTruncationLimit]
    change AdicCompletion.of I (AdicCompletion I M)
      (AdicCompletion.of I M (finiteCompletionValue I M
        ((AdicCompletion.ofLinearEquiv I (AdicCompletion I M)).symm
          (AdicCompletion.map I (truncationLimitToCompletion I M) x)))) = _
    rw [of_finiteCompletionValue]
    exact AdicCompletion.of_ofLinearEquiv_symm I _

/-- The module comparison has both directions explicitly specified. -/
noncomputable def counitModuleEquiv (I : Ideal A) (M : FGModuleCat (AdicCompletion I A)) :
    M ≃ₗ[AdicCompletion I A] AdicCompletion I (limitModule ((truncationFunctor I).obj M)) :=
  { counitInv I M with
    invFun := counitHomFun I M
    left_inv := (counit_inverse_laws I M).1
    right_inv := (counit_inverse_laws I M).2 }

/-- Naturality of the canonical map from a finite module to its completed quotient limit. -/
theorem counitInv_naturality (I : Ideal A)
    {M N : FGModuleCat (AdicCompletion I A)} (f : M ⟶ N) :
    (counitInv I N).comp f.hom.hom =
      ((completionFunctor I).map ((truncationFunctor I).map f)).hom.hom.comp
        (counitInv I M) := by
  let α := Functor.whiskerRight (truncationSystemMap I f)
    (forget₂ (FGModuleCat A) (ModuleCat A))
  apply LinearMap.ext
  intro x
  change AdicCompletion.of I _ (toTruncationLimit I N (f.hom.hom x)) =
    AdicCompletion.map I (limMap α).hom
      (AdicCompletion.of I _ (toTruncationLimit I M x))
  rw [AdicCompletion.map_of]
  apply congrArg (AdicCompletion.of I _)
  apply limitModule_ext
  intro n
  rw [toTruncationLimit_projection]
  have hp := congrArg (fun k ↦ k.hom (toTruncationLimit I M x)) (limMap_π α (op n))
  change (limit.π (moduleSystem ((truncationFunctor I).obj N)) (op n)).hom
      ((limMap α).hom (toTruncationLimit I M x)) =
    ((truncationSystemMap I f).app (op n)).hom.hom
      ((limit.π (moduleSystem ((truncationFunctor I).obj M)) (op n)).hom
        (toTruncationLimit I M x)) at hp
  rw [toTruncationLimit_projection] at hp
  exact hp.symm

/-- The counit is assembled using the quotient cone and the explicit family evaluation. -/
noncomputable def truncationCompletionCounitIso (I : Ideal A) :
    truncationFunctor I ⋙ completionFunctor I ≅ 𝟭 (FGModuleCat (AdicCompletion I A)) :=
  (NatIso.ofComponents (fun M ↦ by
    letI : Module.Finite (AdicCompletion I A)
        (AdicCompletion I (limitModule ((truncationFunctor I).obj M))) :=
      (completedModule I ((truncationFunctor I).obj M)).property
    exact (counitModuleEquiv I M).toFGModuleCatIso) (by
    intro M N f
    apply FGModuleCat.hom_ext
    exact counitInv_naturality I f)).symm

omit [IsNoetherianRing A] in
set_option backward.isDefEq.respectTransparency false in
/-- Linear maps between completions agree if they agree on the original module. -/
theorem completionLinearMap_ext (I : Ideal A) (hI : I.FG)
    {L N : Type u} [AddCommGroup L] [Module A L] [AddCommGroup N] [Module A N]
    (f g : AdicCompletion I L →ₗ[A] AdicCompletion I N)
    (h : ∀ y, f (AdicCompletion.of I L y) = g (AdicCompletion.of I L y)) : f = g := by
  apply LinearMap.ext
  intro x
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule A L)).mkQ_surjective (x.val n)
  have hx : x - AdicCompletion.of I L y ∈
      I ^ n • (⊤ : Submodule A (AdicCompletion I L)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI]
    change AdicCompletion.eval I L n (x - AdicCompletion.of I L y) = 0
    rw [map_sub, AdicCompletion.eval_of, sub_eq_zero]
    exact hy.symm
  have hf : (f x).val n = (f (AdicCompletion.of I L y)).val n := by
    have hf := linearMap_mem_smul (I ^ n) f hx
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI] at hf
    change AdicCompletion.eval I N n (f (x - AdicCompletion.of I L y)) = 0 at hf
    simpa only [map_sub, sub_eq_zero, AdicCompletion.eval_apply] using hf
  have hg : (g x).val n = (g (AdicCompletion.of I L y)).val n := by
    have hg := linearMap_mem_smul (I ^ n) g hx
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI] at hg
    change AdicCompletion.eval I N n (g (x - AdicCompletion.of I L y)) = 0 at hg
    simpa only [map_sub, sub_eq_zero, AdicCompletion.eval_apply] using hg
  rw [hf, h, hg]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit unit and counit satisfy the triangle identity for completion. -/
theorem completionTruncation_triangle (I : Ideal A) (F : AffineCoherentFormalModules A I) :
    (completionFunctor I).map ((completionTruncationUnitIso I).hom.app F) ≫
      (truncationCompletionCounitIso I).hom.app ((completionFunctor I).obj F) =
        𝟙 ((completionFunctor I).obj F) := by
  apply (cancel_mono ((truncationCompletionCounitIso I).inv.app
    ((completionFunctor I).obj F))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app]
  apply FGModuleCat.hom_ext
  apply LinearMap.restrictScalars_injective A
  apply completionLinearMap_ext I (IsNoetherian.noetherian I)
  intro y
  change AdicCompletion.map I _ (AdicCompletion.of I _ y) =
    AdicCompletion.of I _ (toTruncationLimit I (completedModule I F)
      (AdicCompletion.of I _ y))
  rw [AdicCompletion.map_of]
  apply congrArg (AdicCompletion.of I _)
  apply limitModule_ext
  intro n
  rw [toTruncationLimit_projection]
  have hp := congrArg (fun k ↦ k.hom y)
    (limMap_π (Functor.whiskerRight
      ((completionTruncationUnitIso I).hom.app F).hom
      (forget₂ (FGModuleCat A) (ModuleCat A))) (op n))
  change (limit.π (moduleSystem ((truncationFunctor I).obj (completedModule I F)))
    (op n)).hom _ = _ at hp
  exact hp.trans (unitStageInv_eq_mk_of_projection I F n _ y rfl)

/-- The category equivalence with its explicit truncation inverse and comparison maps. -/
noncomputable def affineCoherentFormalModulesEquiv (I : Ideal A) :
    AffineCoherentFormalModules A I ≌ FGModuleCat (AdicCompletion I A) where
  functor := completionFunctor I
  inverse := truncationFunctor I
  unitIso := completionTruncationUnitIso I
  counitIso := truncationCompletionCounitIso I
  functor_unitIso_comp := completionTruncation_triangle I

@[simp]
theorem affineCoherentFormalModulesEquiv_inverse (I : Ideal A) :
    (affineCoherentFormalModulesEquiv I).inverse = truncationFunctor I := rfl

/-- Equivalence is a consequence of the explicit functors and comparison isomorphisms. -/
instance completionFunctor_isEquivalence (I : Ideal A) :
    (completionFunctor I).IsEquivalence :=
  (affineCoherentFormalModulesEquiv I).isEquivalence_functor

end AffineCoherentFormalModules

end CategoryTheory.SequentialInverseSystem
