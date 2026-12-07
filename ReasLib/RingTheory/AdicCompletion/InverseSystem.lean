module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Positive.Cone
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits
public import ReasLib.RingTheory.AdicCompletion.Completeness
public import ReasLib.RingTheory.AdicCompletion.QuotientSystem.Limits

/-!
# Adic Completion and Positive Inverse Systems

This leaf owns the comparison between an adic completion and the limit of a
positive inverse system.  It is organized around a compatible cone, so a
family of stage maps and its naturality are represented once by the standard
categorical object rather than repeated as separate hypotheses.

@stack 0G1Q
@stack 09B8
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u v

namespace CategoryTheory.PNatInverseSystem.Cone

variable {R : Type u} [CommRing R]
variable {F : PNatInverseSystem (ModuleCat.{v} R)}

/-- The map from the quotient of a cone vertex by `I ^ n` to the `n`th stage,
obtained by descending the cone stage map. -/
abbrev adicQuotientStageMap
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    (n : ℕ+) :
    (s.pt ⧸ I ^ (n : ℕ) • (⊤ : Submodule R s.pt)) →ₗ[R] F.stage n :=
  (I ^ (n : ℕ) • (⊤ : Submodule R s.pt)).liftQ
    (PNatInverseSystem.Cone.stageMap s n).hom (h_ker n)

/-- The descended quotient-stage map recovers the original cone stage map on
representatives. -/
theorem adicQuotientStageMap_comp_mkQ
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    (n : ℕ+) :
    (PNatInverseSystem.Cone.adicQuotientStageMap s I h_ker n).comp
        (Submodule.mkQ (I ^ (n : ℕ) • (⊤ : Submodule R s.pt))) =
      (PNatInverseSystem.Cone.stageMap s n).hom := by
  rfl

/-- The kernel of a descended cone stage map is the image of the original
stage-map kernel in the corresponding quotient. -/
theorem ker_adicQuotientStageMap
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    (n : ℕ+) :
    LinearMap.ker (PNatInverseSystem.Cone.adicQuotientStageMap s I h_ker n) =
      (LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom).map
        (Submodule.mkQ (I ^ (n : ℕ) • (⊤ : Submodule R s.pt))) := by
  exact Submodule.ker_liftQ _ _ _

/-- Stagewise annihilation by `I ^ n` implies that the `n`th cone stage map
kills `I ^ n` times its whole vertex. -/
theorem pow_smul_top_le_ker_stageMap_of_annihilated
    (s : Cone F) (I : Ideal R)
    (h_annihilated : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) = ⊥) :
    ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom := by
  intro n
  apply Submodule.map_le_iff_le_comap.mp
  rw [Submodule.map_smul'', Submodule.map_top]
  exact (Submodule.smul_mono le_rfl le_top).trans
    (le_of_eq (h_annihilated n))

/-- The natural transformation from the positive quotient system of a cone
vertex to the target system, obtained from all descended stage maps. -/
noncomputable def adicQuotientNatTrans
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom) :
    AdicCompletion.positiveQuotientSystem I s.pt ⟶ F where
  app i := ModuleCat.ofHom
    (PNatInverseSystem.Cone.adicQuotientStageMap s I h_ker (OrderDual.ofDual i))
  naturality := by
    intro i j f
    ext x
    refine Quotient.inductionOn x (fun y ↦ ?_)
    exact (congrArg (fun g ↦ g.hom y) (s.w f)).symm

/-- The canonical comparison from the adic completion of a cone vertex to the
limit of the target positive inverse system. -/
noncomputable def adicCompletionComparison
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    [HasLimit F] :
    ModuleCat.of R (AdicCompletion I s.pt) ⟶ (limit F : ModuleCat R) :=
  AdicCompletion.toLimit I s.pt
    (PNatInverseSystem.Cone.adicQuotientNatTrans s I h_ker)

/-- The cone-based completion comparison evaluates at stage `n` by first
taking the `n`th completion coordinate and then applying the descended cone
stage map. -/
theorem adicCompletionComparison_comp_limitProjection
    (s : Cone F) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    [HasLimit F] (n : ℕ+) :
    PNatInverseSystem.Cone.adicCompletionComparison s I h_ker ≫ F.limitProjection n =
      ModuleCat.ofHom
        ((PNatInverseSystem.Cone.adicQuotientStageMap s I h_ker n).comp
          (AdicCompletion.eval I s.pt (n : ℕ))) := by
  exact AdicCompletion.toLimit_comp_limitProjection I s.pt
    (PNatInverseSystem.Cone.adicQuotientNatTrans s I h_ker) n

/-- The completion-to-limit comparison specialized to a stagewise
annihilated positive inverse system. -/
noncomputable def adicCompletionComparisonOfAnnihilated
    (s : Cone F) (I : Ideal R)
    (h_annihilated : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) = ⊥)
    [HasLimit F] :
    ModuleCat.of R (AdicCompletion I s.pt) ⟶ limit F :=
  PNatInverseSystem.Cone.adicCompletionComparison s I
    (PNatInverseSystem.Cone.pow_smul_top_le_ker_stageMap_of_annihilated
      s I h_annihilated)

/-- The comparison from the tensor presentation of an adic completion to the
limit of a positive inverse system. -/
noncomputable def tensorToLimit
    {G : PNatInverseSystem (ModuleCat.{max u v} R)}
    (s : Cone G) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    [HasLimit G] :
    ModuleCat.of R (AdicCompletion I R ⊗[R] s.pt) ⟶ (limit G : ModuleCat R) :=
  ModuleCat.ofHom <|
    (PNatInverseSystem.Cone.adicCompletionComparison s I h_ker).hom ∘ₗ
      LinearMap.restrictScalars R (AdicCompletion.ofTensorProduct I s.pt)

/-- The tensor-to-limit comparison specialized to stagewise annihilation. -/
noncomputable def tensorToLimitOfAnnihilated
    {G : PNatInverseSystem (ModuleCat.{max u v} R)}
    (s : Cone G) (I : Ideal R)
    (h_annihilated : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (G.stage n)) = ⊥)
    [HasLimit G] :
    ModuleCat.of R (AdicCompletion I R ⊗[R] s.pt) ⟶ (limit G : ModuleCat R) :=
  PNatInverseSystem.Cone.tensorToLimit s I
    (PNatInverseSystem.Cone.pow_smul_top_le_ker_stageMap_of_annihilated
      s I h_annihilated)

/-- Projecting the tensor-to-limit comparison to a stage evaluates the
completion tensor factor before applying the descended cone stage map. -/
theorem tensorToLimit_comp_limitProjection
    {G : PNatInverseSystem (ModuleCat.{max u v} R)}
    (s : Cone G) (I : Ideal R)
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R s.pt) ≤
        LinearMap.ker (PNatInverseSystem.Cone.stageMap s n).hom)
    [HasLimit G] (n : ℕ+) :
    PNatInverseSystem.Cone.tensorToLimit s I h_ker ≫ G.limitProjection n =
      ModuleCat.ofHom
        ((PNatInverseSystem.Cone.adicQuotientStageMap s I h_ker n).comp
          ((AdicCompletion.eval I s.pt (n : ℕ)).comp
            (LinearMap.restrictScalars R (AdicCompletion.ofTensorProduct I s.pt)))) := by
  have h := congrArg ModuleCat.Hom.hom
    (PNatInverseSystem.Cone.adicCompletionComparison_comp_limitProjection s I h_ker n)
  apply ModuleCat.hom_ext
  exact congrArg (fun f ↦ f.comp
    (LinearMap.restrictScalars R (AdicCompletion.ofTensorProduct I s.pt))) h

end CategoryTheory.PNatInverseSystem.Cone

namespace CategoryTheory.PNatInverseSystem

variable {R : Type u} [CommRing R]

/-- The map from the `I ^ n` quotient of an inverse limit to its `n`th stage,
obtained by descending the canonical limit projection. -/
abbrev limitProjectionQuotient
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n))
    (n : ℕ+) :
    ((limit F : ModuleCat R) ⧸
        I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R))) →ₗ[R] F.stage n :=
  (I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R))).liftQ
    (F.limitProjectionLinearMap n) (h_ker n)

/-- The descended limit projection recovers the canonical projection on
quotient representatives. -/
theorem limitProjectionQuotient_comp_mkQ
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n))
    (n : ℕ+) :
    (F.limitProjectionQuotient I h_ker n).comp
        (Submodule.mkQ
          (I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)))) =
      F.limitProjectionLinearMap n := by
  rfl

/-- If every positive stage is annihilated by the corresponding power of `I`,
then the same power is killed by the corresponding projection from the limit. -/
theorem pow_smul_top_le_ker_limitProjection_of_stagewise_annihilated
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_annihilated : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) = ⊥) :
    ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n) := by
  intro n
  apply Submodule.map_le_iff_le_comap.mp
  rw [Submodule.map_smul'', Submodule.map_top]
  exact (Submodule.smul_mono le_rfl le_top).trans
    (le_of_eq (h_annihilated n))

/-- The canonical map from the adic completion of an inverse limit back to
that inverse limit, under a stagewise kernel condition. -/
noncomputable def completionToLimit
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n)) :
    ModuleCat.of R (AdicCompletion I (limit F : ModuleCat R)) ⟶ limit F :=
  CategoryTheory.PNatInverseSystem.Cone.adicCompletionComparison
    (limit.cone F) I h_ker

/-- The completion-to-limit map is a left inverse to the canonical map from
the limit into its adic completion. -/
theorem of_comp_completionToLimit
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) [HasLimit F]
    (h_ker : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) ≤
        LinearMap.ker (F.limitProjectionLinearMap n)) :
    ModuleCat.ofHom (AdicCompletion.of I (limit F : ModuleCat R)) ≫
        F.completionToLimit I h_ker = 𝟙 (limit F) := by
  apply limit.hom_ext
  intro i
  ext x
  exact congrArg (fun g ↦ g.hom (AdicCompletion.of I (limit F : ModuleCat R) x))
    (CategoryTheory.PNatInverseSystem.Cone.adicCompletionComparison_comp_limitProjection
      (limit.cone F) I h_ker (OrderDual.ofDual i))

/-- Stagewise annihilation makes the inverse limit `I`-adically complete
whenever `I` is finitely generated. -/
@[stacks 0G1Q "adic completeness of an inverse limit"]
theorem isAdicComplete_limit_of_stagewise_annihilated
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_annihilated : ∀ n : ℕ+,
      I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) = ⊥) :
    IsAdicComplete I (limit F : ModuleCat R) := by
  let M := (limit F : ModuleCat R)
  let N := AdicCompletion I M
  have hker := F.pow_smul_top_le_ker_limitProjection_of_stagewise_annihilated I h_annihilated
  let q (i : OrderDual ℕ+) := (I ^ ((OrderDual.ofDual i : ℕ+) : ℕ) •
    (⊤ : Submodule R M)).liftQ (limit.π F i).hom (hker (OrderDual.ofDual i))
  let s : Cone F :=
    { pt := ModuleCat.of R N
      π :=
        { app := fun i ↦ ModuleCat.ofHom ((q i).comp
            (AdicCompletion.eval I M ((OrderDual.ofDual i : ℕ+) : ℕ)))
          naturality := by
            intro i j f
            ext z
            change q j (z.val ((OrderDual.ofDual j : ℕ+) : ℕ)) =
              (F.map f).hom (q i (z.val ((OrderDual.ofDual i : ℕ+) : ℕ)))
            rw [← z.prop (show ((OrderDual.ofDual j : ℕ+) : ℕ) ≤
              ((OrderDual.ofDual i : ℕ+) : ℕ) from leOfHom f)]
            refine Quotient.inductionOn (z.val ((OrderDual.ofDual i : ℕ+) : ℕ))
              (fun x ↦ ?_)
            exact (congrArg (fun g ↦ g.hom x) (limit.w F f)).symm } }
  let f : M →ₗ[R] N := AdicCompletion.of I M
  let g : N →ₗ[R] M := (limit.lift F s).hom
  have hgf (x : M) : g (f x) = x := by
    apply (Types.isLimitEquivSections
      (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit F))).injective
    apply Subtype.ext
    funext i
    change (limit.lift F s ≫ limit.π F i).hom (f x) = (limit.π F i).hom x
    rw [limit.lift_π]
    change q i (AdicCompletion.eval I M ((OrderDual.ofDual i : ℕ+) : ℕ)
      (AdicCompletion.of I M x)) = (limit.π F i).hom x
    rw [AdicCompletion.eval_of]
    rfl
  have hn := AdicCompletion.isAdicComplete (M := M) h_finite
  refine
    { toIsHausdorff := AdicCompletion.of_injective_iff.mp
        (Function.LeftInverse.injective hgf)
      toIsPrecomplete := ?_ }
  constructor
  intro x hx
  have hx' : ∀ {a b : ℕ}, a ≤ b → f (x a) ≡ f (x b)
      [SMOD (I ^ a • (⊤ : Submodule R N))] := by
    intro a b hab
    apply SModEq.mono ?_ ((hx hab).map f)
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  obtain ⟨L, hL⟩ := hn.toIsPrecomplete.prec hx'
  refine ⟨g L, fun k ↦ ?_⟩
  have h : g (f (x k)) ≡ g L [SMOD (I ^ k • (⊤ : Submodule R M))] := by
    apply SModEq.mono ?_ ((hL k).map g)
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  simpa only [hgf] using h

/-- Successive kernel identifications imply the corresponding annihilation
condition at every positive stage. -/
theorem stagewise_annihilated_of_stepKernel
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R)
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1)))) :
    ∀ n : ℕ+, I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) = ⊥ := by
  intro n
  have hmap : (I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1)))).map
      (F.stepLinearMap n) = I ^ (n : ℕ) • (⊤ : Submodule R (F.stage n)) := by
    rw [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (h_step_surjective n)]
  rw [← hmap, ← h_step_kernel n]
  apply le_antisymm ?_ bot_le
  rintro _ ⟨y, hy, rfl⟩
  exact LinearMap.mem_ker.mp hy

/-- The kernel of the projection to stage `n` is exactly the `n`th ideal-power
multiple of the limit. The proof successively corrects a kernel element by
ideal-power multiples and uses adic completeness; it does not use a quotient
comparison equivalence. -/
theorem ker_limitProjectionLinearMap_of_successiveIdealPowerQuotients
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1))))
    (n : ℕ+) :
    LinearMap.ker (F.limitProjectionLinearMap n) =
      I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R)) := by
  classical
  let M := (limit F : ModuleCat R)
  have h_ann := F.stagewise_annihilated_of_stepKernel I h_step_surjective h_step_kernel
  have hkill := F.pow_smul_top_le_ker_limitProjection_of_stagewise_annihilated I h_ann
  letI : IsAdicComplete I M := F.isAdicComplete_limit_of_stagewise_annihilated I h_finite h_ann
  apply le_antisymm ?_ (hkill n)
  intro x hx
  let d : ℕ → ℕ+ := fun k ↦ ⟨(n : ℕ) + k, Nat.add_pos_left n.pos k⟩
  have hd_mono {a b : ℕ} (h : a ≤ b) : d a ≤ d b := by
    change (n : ℕ) + a ≤ (n : ℕ) + b
    exact Nat.add_le_add_left h _
  have hnext (k : ℕ) (y : M) (hy : F.limitProjectionLinearMap (d k) y = 0) :
      ∃ z : M, F.limitProjectionLinearMap (d (k + 1)) z = 0 ∧
        y ≡ z [SMOD (I ^ (d k : ℕ) • (⊤ : Submodule R M))] := by
    have hcompat := congrArg (fun f : M →ₗ[R] F.stage (d k) ↦ f y)
      (F.limitProjectionLinearMap_comp_stepLinearMap (d k))
    rw [LinearMap.comp_apply] at hcompat
    have hy' : F.limitProjectionLinearMap (d (k + 1)) y ∈
        I ^ (d k : ℕ) • (⊤ : Submodule R (F.stage (d (k + 1)))) := by
      change F.limitProjectionLinearMap (d k + 1) y ∈
        I ^ (d k : ℕ) • (⊤ : Submodule R (F.stage (d k + 1)))
      rw [← h_step_kernel, LinearMap.mem_ker]
      exact hcompat.trans hy
    have hmap : (I ^ (d k : ℕ) • (⊤ : Submodule R M)).map
        (F.limitProjectionLinearMap (d (k + 1))) =
        I ^ (d k : ℕ) • (⊤ : Submodule R (F.stage (d (k + 1)))) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr
        (F.limitProjectionLinearMap_surjective_of_stepLinearMap_surjective
          h_step_surjective (d (k + 1)))]
    rw [← hmap] at hy'
    obtain ⟨t, ht, hty⟩ := hy'
    refine ⟨y - t, ?_, ?_⟩
    · simp only [map_sub, hty, sub_self]
    · rw [SModEq.sub_mem, sub_sub_cancel]
      exact ht
  let next (k : ℕ) (y : LinearMap.ker (F.limitProjectionLinearMap (d k))) :
      LinearMap.ker (F.limitProjectionLinearMap (d (k + 1))) :=
    ⟨(hnext k y.val (LinearMap.mem_ker.mp y.property)).choose,
      (hnext k y.val (LinearMap.mem_ker.mp y.property)).choose_spec.1⟩
  let y : (k : ℕ) → LinearMap.ker (F.limitProjectionLinearMap (d k)) :=
    fun k ↦ Nat.recOn k ⟨x, hx⟩ next
  have hstep (k : ℕ) : (y k).val ≡ (y (k + 1)).val
      [SMOD (I ^ (d k : ℕ) • (⊤ : Submodule R M))] := by
    change (y k).val ≡ (next k (y k)).val
      [SMOD (I ^ (d k : ℕ) • (⊤ : Submodule R M))]
    exact (hnext k (y k).val (LinearMap.mem_ker.mp (y k).property)).choose_spec.2
  have hpair {a b : ℕ} (hab : a ≤ b) : (y a).val ≡ (y b).val
      [SMOD (I ^ (d a : ℕ) • (⊤ : Submodule R M))] := by
    induction b, hab using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ b hab ih =>
        exact ih.trans (SModEq.mono
          (Submodule.smul_mono (Ideal.pow_le_pow_right (hd_mono hab)) le_rfl) (hstep b))
  have hcauchy : ∀ {a b : ℕ}, a ≤ b → (y a).val ≡ (y b).val
      [SMOD (I ^ a • (⊤ : Submodule R M))] := by
    intro a b hab
    exact SModEq.mono (Submodule.smul_mono
      (Ideal.pow_le_pow_right (show a ≤ (d a : ℕ) from Nat.le_add_left _ _)) le_rfl)
      (hpair hab)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (show IsPrecomplete I M from inferInstance) hcauchy
  have hzero : L = 0 := by
    apply (Types.isLimitEquivSections
      (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit F))).injective
    apply Subtype.ext
    funext i
    let m := OrderDual.ofDual i
    change F.limitProjectionLinearMap m L = F.limitProjectionLinearMap m 0
    rw [map_zero]
    have hm : m ≤ d (m : ℕ) := Nat.le_add_left _ _
    have hyzero : F.limitProjectionLinearMap m (y (m : ℕ)).val = 0 := by
      have hyker : F.limitProjectionLinearMap (d (m : ℕ)) (y (m : ℕ)).val = 0 :=
        LinearMap.mem_ker.mp (y (m : ℕ)).property
      calc
        F.limitProjectionLinearMap m (y (m : ℕ)).val =
            F.transitionLinearMap hm (F.limitProjectionLinearMap (d (m : ℕ)) (y (m : ℕ)).val) := by
          exact congrArg (fun f => f (y (m : ℕ)).val)
            (OrderDualInverseSystem.limitProjectionLinearMap_comp_transitionLinearMap F hm).symm
        _ = 0 := by rw [hyker, map_zero]
    have hdiff := hkill m (SModEq.sub_mem.mp (hL (m : ℕ)))
    rw [LinearMap.mem_ker, map_sub, hyzero, zero_sub, neg_eq_zero] at hdiff
    exact hdiff
  have hstart := (hpair (Nat.zero_le (n : ℕ))).trans (hL (n : ℕ))
  rw [hzero, SModEq.zero] at hstart
  exact hstart

/-- Under the successive quotient hypotheses, each descended projection from
the inverse limit is bijective. -/
theorem limitProjectionQuotient_bijective_of_successiveIdealPowerQuotients
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1)))) :
    ∀ n : ℕ+,
      Function.Bijective
        (F.limitProjectionQuotient I
          (F.pow_smul_top_le_ker_limitProjection_of_stagewise_annihilated I
            (F.stagewise_annihilated_of_stepKernel I h_step_surjective h_step_kernel)) n) := by
  intro n
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _
      (F.ker_limitProjectionLinearMap_of_successiveIdealPowerQuotients I h_finite
        h_step_surjective h_step_kernel n).le
  · intro x
    refine ⟨Submodule.Quotient.mk (F.limitProjectionSection h_step_surjective n x), ?_⟩
    exact F.limitProjectionLinearMap_section h_step_surjective n x

/-- The canonical linear equivalence from the `I ^ n` quotient of the inverse
limit to stage `n` under the successive ideal-power quotient hypotheses. -/
@[stacks 09B8 "successive ideal-power quotient inverse limit"]
noncomputable def limitProjectionQuotientEquiv
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1))))
    (n : ℕ+) :
    ((limit F : ModuleCat R) ⧸
        I ^ (n : ℕ) • (⊤ : Submodule R (limit F : ModuleCat R))) ≃ₗ[R] F.stage n :=
  { F.limitProjectionQuotient I
      (F.pow_smul_top_le_ker_limitProjection_of_stagewise_annihilated I
        (F.stagewise_annihilated_of_stepKernel I h_step_surjective h_step_kernel)) n with
    invFun := fun x ↦ Submodule.Quotient.mk (F.limitProjectionSection h_step_surjective n x)
    left_inv := by
      intro x
      apply (F.limitProjectionQuotient_bijective_of_successiveIdealPowerQuotients I h_finite
        h_step_surjective h_step_kernel n).injective
      exact F.limitProjectionLinearMap_section h_step_surjective n _
    right_inv := F.limitProjectionLinearMap_section h_step_surjective n }

/-- The inverse quotient comparison is the class of a recursively lifted
compatible family. -/
theorem limitProjectionQuotientEquiv_symm_apply
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1))))
    (n : ℕ+) (x : F.stage n) :
    (F.limitProjectionQuotientEquiv I h_finite h_step_surjective h_step_kernel n).symm x =
      Submodule.Quotient.mk (F.limitProjectionSection h_step_surjective n x) := rfl

/-- The quotient equivalence for successive ideal-power quotients sends a
representative to its canonical inverse-limit projection. -/
theorem limitProjectionQuotientEquiv_apply_mk
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1))))
    (n : ℕ+) (x : (limit F : ModuleCat R)) :
    F.limitProjectionQuotientEquiv I h_finite h_step_surjective h_step_kernel n
        (Submodule.Quotient.mk x) = F.limitProjectionLinearMap n x := rfl

/-- The inverse limit of successive ideal-power quotient stages is adically
complete. -/
@[stacks 09B8 "adic completeness after successive ideal-power quotients"]
theorem isAdicComplete_limit_of_successiveIdealPowerQuotients
    (F : PNatInverseSystem (ModuleCat.{v} R)) (I : Ideal R) (h_finite : I.FG) [HasLimit F]
    (h_step_surjective : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (h_step_kernel : ∀ n : ℕ+,
      LinearMap.ker (F.stepLinearMap n) =
        I ^ (n : ℕ) • (⊤ : Submodule R (F.stage (n + 1)))) :
    IsAdicComplete I (limit F : ModuleCat R) :=
  F.isAdicComplete_limit_of_stagewise_annihilated I h_finite
    (F.stagewise_annihilated_of_stepKernel I h_step_surjective h_step_kernel)

end CategoryTheory.PNatInverseSystem
