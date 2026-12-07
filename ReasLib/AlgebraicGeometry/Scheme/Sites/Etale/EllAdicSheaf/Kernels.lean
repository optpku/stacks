module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Eventual

/-!
# Kernels and cokernels of morphisms of ℤ_[ℓ]-sheaves

The cokernel of a morphism of `ℤ_[ℓ]`-sheaves is the inverse system of stagewise cokernels.
The kernel is obtained by applying `ofEventuallyConstant` to the stable-image system of
naive kernels, whose stage `n` is the kernel of the map from the naive kernel into the
product of cokernels of later transitions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The naive inverse system of stagewise kernels of a morphism of `ℤ_[ℓ]`-sheaves. -/
abbrev naiveKerSystem {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  kernel (hom α)

/-- Stage `n` of the naive kernel system is the kernel of the stage-`n` component. -/
def naiveKerSystem_objIso {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (naiveKerSystem α).family n ≅ kernel (hom_app α n) :=
  PreservesKernel.iso
    ((CategoryTheory.evaluation ℕᵒᵖ (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})).obj (op n)) (hom α)

/-- The map from naive kernel stage `n` to the product of cokernels of all later
transitions. Its kernel is the stable image at stage `n`. -/
def stableImageToCokernelProduct {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (naiveKerSystem α).family n ⟶
      ∏ᶜ fun k : ℕ ↦ cokernel ((naiveKerSystem α).transitionMap (Nat.le_add_left n k)) :=
  Pi.lift fun k ↦
    cokernel.π ((naiveKerSystem α).transitionMap (Nat.le_add_left n k))

/-- Stage `n` of the stable-image tower, i.e. the intersection of images of
transitions from later naive kernel stages. -/
def stableImageStage {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel (stableImageToCokernelProduct α n)

/-- The naive-kernel successor maps the stable image at stage `n + 1` into the
kernel of the stage-`n` cokernel-product comparison. -/
theorem stableImageStepMap_comp_eq_zero {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (kernel.ι (stableImageToCokernelProduct α (n + 1)) ≫ (naiveKerSystem α).stepMap n) ≫
      stableImageToCokernelProduct α n = 0 := by
  apply Pi.hom_ext
  intro k
  let K := naiveKerSystem α
  let P := stableImageToCokernelProduct α (n + 1)
  let Q := stableImageToCokernelProduct α n
  let t := K.transitionMap (Nat.le_add_left (n + 1) k)
  let s := K.transitionMap (Nat.le_add_left n k)
  have hcomponent : P ≫
      Pi.π (fun j : ℕ ↦ cokernel ((naiveKerSystem α).transitionMap
        (Nat.le_add_left (n + 1) j))) k = cokernel.π t := by
    dsimp only [P, stableImageToCokernelProduct]
    simpa [t] using (Pi.lift_π
      (fun j ↦ cokernel.π
        ((naiveKerSystem α).transitionMap (Nat.le_add_left (n + 1) j))) k)
  have hcomponentQ : Q ≫
      Pi.π (fun j : ℕ ↦ cokernel ((naiveKerSystem α).transitionMap
        (Nat.le_add_left n j))) k = cokernel.π s := by
    dsimp only [Q, stableImageToCokernelProduct]
    simpa [s] using (Pi.lift_π
      (fun j ↦ cokernel.π
        ((naiveKerSystem α).transitionMap (Nat.le_add_left n j))) k)
  have hcomp : t ≫ K.stepMap n = K.stepMap (k + n) ≫ s := by
    dsimp only [t, s, SequentialInverseSystem.stepMap,
      SequentialInverseSystem.transitionMap]
    rw [← K.map_comp, ← K.map_comp]
    congr 1
  let m := cokernel.map t s (K.stepMap (k + n)) (K.stepMap n) hcomp
  have hmap : cokernel.π t ≫ m = K.stepMap n ≫ cokernel.π s := by
    dsimp only [m]
    exact cokernel.π_desc _ _ _
  have hi : kernel.ι P ≫ cokernel.π t = 0 := by
    rw [← hcomponent, ← Category.assoc, kernel.condition, zero_comp]
  change (kernel.ι P ≫ K.stepMap n) ≫ Q ≫
    Pi.π (fun j : ℕ ↦ cokernel ((naiveKerSystem α).transitionMap
      (Nat.le_add_left n j))) k = 0 ≫ _
  rw [Category.assoc, hcomponentQ, ← hmap, ← Category.assoc, hi]
  simp only [zero_comp]

/-- Successor maps of the stable-image tower, induced by naive-kernel transitions. -/
def stableImageStepMap {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    stableImageStage α (n + 1) ⟶ stableImageStage α n :=
  kernel.lift (stableImageToCokernelProduct α n)
    (kernel.ι (stableImageToCokernelProduct α (n + 1)) ≫ (naiveKerSystem α).stepMap n)
    (stableImageStepMap_comp_eq_zero α n)

/-- The stable-image inverse system `{∩_{m ≥ n} Im(Ker φ_m → Ker φ_n)}`. -/
def stableImageSystem {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Functor.ofOpSequence (stableImageStepMap α)

/-- Stage `n` of `stableImageSystem` is the named stable-image object. -/
theorem stableImageSystem_obj {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (stableImageSystem α).family n = stableImageStage α n := rfl

/-- Successor maps of `stableImageSystem` are the named stable-image step maps. -/
theorem stableImageSystem_stepMap {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (stableImageSystem α).stepMap n = stableImageStepMap α n := by
  simp [stableImageSystem, Functor.ofOpSequence_map_homOfLE_succ]

/-- Each stable-image stage is annihilated by `ℓ^{n+1}`. -/
theorem stableImageSystem_isKilled {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    ∀ n, (ℓ ^ (n + 1)) • 𝟙 ((stableImageSystem α).family n) = 0 := by
  intro n
  change (ℓ ^ (n + 1)) • 𝟙 (kernel (stableImageToCokernelProduct α n)) = 0
  have hker : (ℓ ^ (n + 1)) • 𝟙 (kernel (hom_app α n)) = 0 := by
    apply (cancel_mono (kernel.ι (hom_app α n))).1
    rw [zero_comp]
    calc
      _ = kernel.ι (hom_app α n) ≫
          ((ℓ ^ (n + 1)) • 𝟙 (F.stage n)) := by
        simp only [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
      _ = 0 := by rw [F.isKilled, comp_zero]
  have hnaive : (ℓ ^ (n + 1)) • 𝟙 ((naiveKerSystem α).family n) = 0 := by
    apply (cancel_mono (naiveKerSystem_objIso α n).hom).1
    rw [zero_comp]
    calc
      _ = (naiveKerSystem_objIso α n).hom ≫
          ((ℓ ^ (n + 1)) • 𝟙 (kernel (hom_app α n))) := by
        simp only [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
      _ = 0 := by simp [hker]
  apply (cancel_mono (kernel.ι (stableImageToCokernelProduct α n))).1
  rw [zero_comp]
  calc
    _ = kernel.ι (stableImageToCokernelProduct α n) ≫
        ((ℓ ^ (n + 1)) • 𝟙 ((naiveKerSystem α).family n)) := by
      simp only [nsmul_comp, comp_nsmul, Category.id_comp, Category.comp_id]
    _ = 0 := by simp [hnaive]

/-- Each stable-image stage is constructible as an étale sheaf of `ZMod`-modules. -/
theorem stableImageSystem_isConstructible {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    ∀ n, IsConstructibleEtale
      (fun {Y : Scheme.{u}} (f : Y ⟶ X) ↦
        ((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
          X.smallEtaleTopology Y.smallEtaleTopology).obj)
      (fun {Y : Scheme.{u}} (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) ↦
        IsFiniteLocallyConstantAddCommGrp H) ((stableImageSystem α).family n) := sorry

/-- Every nsmul reduction of the stable-image system is eventually constant. -/
theorem stableImageSystem_isEventuallyConstantModNsmul {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    (stableImageSystem α).IsEventuallyConstantModNsmul ℓ := sorry

/-- The kernel of a morphism of `ℤ_[ℓ]`-sheaves, obtained by applying
`ofEventuallyConstant` to the stable-image system of naive kernels. -/
def ker {F G : ZEllSheaf X ℓ} (α : Hom F G) : ZEllSheaf X ℓ :=
  ofEventuallyConstant (stableImageSystem α) (stableImageSystem_isKilled α)
    (stableImageSystem_isConstructible α)
    (stableImageSystem_isEventuallyConstantModNsmul α)

/-- Stage `n` of `ker α` is the inverse limit of the `ℓ^{n+1}`-reductions of the
stable-image system. -/
theorem ker_stage {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (ker α).stage n = limit ((stableImageSystem α).modNsmulSystem ℓ n) := by
  exact ofEventuallyConstant_stage _ _ _ _ n

/-- `ker α` is `ofEventuallyConstant` applied to the stable-image kernel system. -/
theorem ker_spec {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    ker α =
      ofEventuallyConstant (stableImageSystem α) (stableImageSystem_isKilled α)
        (stableImageSystem_isConstructible α)
        (stableImageSystem_isEventuallyConstantModNsmul α) := rfl

/-- Inclusion of a stable-image stage into the corresponding stage of the domain. -/
def stableImageInclusion {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (stableImageSystem α).family n ⟶ F.stage n :=
  kernel.ι (stableImageToCokernelProduct α n) ≫ (kernel.ι (hom α)).app (op n)

/-- Multiplication by `ℓ^{n+1}` vanishes after the stable-image inclusion into `F`. -/
theorem stableImageInclusion_nsmul {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    ((ℓ ^ (n + 1)) • 𝟙 ((stableImageSystem α).family n)) ≫ stableImageInclusion α n = 0 :=
  by
    rw [stableImageSystem_isKilled α n, zero_comp]

/-- The comparison from the stage-`n` nsmul cokernel of the stable-image system to `F`. -/
def stableImageModNsmulToStage {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    nsmulCokernel ((stableImageSystem α).family n) (ℓ ^ (n + 1)) ⟶ F.stage n :=
  cokernel.desc ((ℓ ^ (n + 1)) • 𝟙 ((stableImageSystem α).family n))
    (stableImageInclusion α n) (stableImageInclusion_nsmul α n)

/-- Stage components of the kernel inclusion, via the eventual-system projections. -/
def kerι_app {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (ker α).stage n ⟶ F.stage n :=
  limit.π ((stableImageSystem α).modNsmulSystem ℓ n) (op n) ≫
    stableImageModNsmulToStage α n

set_option backward.isDefEq.respectTransparency false in
/-- Kernel-inclusion components are natural with respect to successor transitions. -/
theorem kerι_naturality {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (ker α).system.map (homOfLE (n.le_add_right 1)).op ≫ kerι_app α n =
      kerι_app α (n + 1) ≫ F.system.map (homOfLE (n.le_add_right 1)).op := by
  let S := stableImageSystem α
  have hstep : S.stepMap n ≫ kernel.ι (stableImageToCokernelProduct α n) =
      kernel.ι (stableImageToCokernelProduct α (n + 1)) ≫ (naiveKerSystem α).stepMap n := by
    dsimp only [S]
    rw [stableImageSystem_stepMap]
    exact kernel.lift_ι _ _ _
  have hincl : S.stepMap n ≫ stableImageInclusion α n =
      stableImageInclusion α (n + 1) ≫ F.system.stepMap n := by
    dsimp only [stableImageInclusion]
    rw [← Category.assoc, hstep, Category.assoc]
    have hnat := (kernel.ι (hom α)).naturality (homOfLE (n.le_add_right 1)).op
    exact (Category.assoc _ _ _).trans
      (congrArg (fun f ↦ kernel.ι (stableImageToCokernelProduct α (n + 1)) ≫ f) hnat)
  have hquot : (S.modNsmulSystem ℓ (n + 1)).stepMap n ≫
      (S.modNsmulReduce ℓ n).app (op n) ≫ stableImageModNsmulToStage α n =
      stableImageModNsmulToStage α (n + 1) ≫ F.system.stepMap n := by
    apply (cancel_epi (cokernel.π
      ((ℓ ^ (n + 2)) • 𝟙 (S.family (n + 1))))).1
    change cokernel.π _ ≫
        (Functor.ofOpSequence (S.modNsmulStepMap ℓ (n + 1))).map
          (homOfLE (n.le_add_right 1)).op ≫ _ = _
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    change cokernel.π ((ℓ ^ (n + 2)) • 𝟙 (S.family (n + 1))) ≫
        nsmulCokernelMap (ℓ ^ (n + 2)) (S.stepMap n) ≫
        nsmulCokernelReduce (S.family n) ℓ (ℓ ^ (n + 1)) ≫
        cokernel.desc ((ℓ ^ (n + 1)) • 𝟙 (S.family n))
          (stableImageInclusion α n) _ =
      cokernel.π ((ℓ ^ (n + 2)) • 𝟙 (S.family (n + 1))) ≫
        cokernel.desc ((ℓ ^ (n + 2)) • 𝟙 (S.family (n + 1)))
          (stableImageInclusion α (n + 1)) _ ≫ F.system.stepMap n
    simp only [nsmulCokernelMap, nsmulCokernelReduce, cokernel.map,
      cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp, Category.assoc]
    erw [cokernel.π_desc_assoc, cokernel.π_desc]
    exact hincl
  change (Functor.ofOpSequence (eventualStepMap S ℓ)).map
      (homOfLE (n.le_add_right 1)).op ≫
      (limit.π (S.modNsmulSystem ℓ n) (op n) ≫ stableImageModNsmulToStage α n) =
    (limit.π (S.modNsmulSystem ℓ (n + 1)) (op (n + 1)) ≫
      stableImageModNsmulToStage α (n + 1)) ≫ F.system.stepMap n
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  change limMap (S.modNsmulReduce ℓ n) ≫
      (limit.π (S.modNsmulSystem ℓ n) (op n) ≫ stableImageModNsmulToStage α n) =
    (limit.π (S.modNsmulSystem ℓ (n + 1)) (op (n + 1)) ≫
      stableImageModNsmulToStage α (n + 1)) ≫ F.system.stepMap n
  rw [← Category.assoc, limMap_π]
  have hw := limit.w (S.modNsmulSystem ℓ (n + 1))
    (homOfLE (n.le_add_right 1)).op
  rw [← hw]
  simpa only [SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap,
    Category.assoc] using
    congrArg (fun f ↦ limit.π (S.modNsmulSystem ℓ (n + 1)) (op (n + 1)) ≫ f) hquot

/-- The kernel inclusion `ker α ⟶ F`. -/
def kerι {F G : ZEllSheaf X ℓ} (α : Hom F G) : Hom (ker α) F :=
  homMk (NatTrans.ofOpSequence (kerι_app α) (kerι_naturality α))

/-- Stage components of `kerι` are the named eventual-system comparisons. -/
theorem kerι_app_eq {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    hom_app (kerι α) n = kerι_app α n := rfl

/-- The kernel inclusion composes to zero with `α`. -/
theorem ker_condition {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    kerι α ≫ α = 0 := by
  apply (homEquiv _ _).injective
  apply NatTrans.ext
  funext j
  let n := j.unop
  change hom_app (kerι α) n ≫ hom_app α n = 0
  rw [kerι_app_eq]
  have hdesc : stableImageModNsmulToStage α n ≫ hom_app α n = 0 := by
    apply (cancel_epi (cokernel.π
      ((ℓ ^ (n + 1)) • 𝟙 ((stableImageSystem α).family n)))).1
    dsimp only [stableImageModNsmulToStage]
    rw [← Category.assoc, cokernel.π_desc]
    have hstage : (kernel.ι (hom α)).app (op n) ≫ hom_app α n = 0 := by
      have h := congrArg (fun f ↦ f.app (op n)) (kernel.condition (hom α))
      change (kernel.ι (hom α)).app (op n) ≫ (hom α).app (op n) = 0 at h
      exact h
    have hincl : stableImageInclusion α n ≫ hom_app α n = 0 := by
      dsimp only [stableImageInclusion]
      simp only [Category.assoc, hstage, comp_zero]
    simpa only [comp_zero] using hincl
  change (limit.π ((stableImageSystem α).modNsmulSystem ℓ n) (op n) ≫
    stableImageModNsmulToStage α n) ≫ hom_app α n = 0
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f ↦ limit.π ((stableImageSystem α).modNsmulSystem ℓ n) (op n) ≫ f)
      hdesc).trans (comp_zero))

/-- The system laws hold for the stagewise cokernel system of a morphism of
`ℤ_[ℓ]`-sheaves. -/
instance instIsZEllSheafSystemCoker {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    IsZEllSheafSystem X ℓ (cokernel (hom α)) := sorry

/-- The cokernel of a morphism of `ℤ_[ℓ]`-sheaves is the inverse system of
stagewise cokernels. -/
def coker {F G : ZEllSheaf X ℓ} (α : Hom F G) : ZEllSheaf X ℓ :=
  ofSystem (cokernel (hom α))
    (instIsZEllSheafSystemCoker α).isKilled
    (instIsZEllSheafSystemCoker α).step_comp_nsmul
    (instIsZEllSheafSystemCoker α).isAdic
    (instIsZEllSheafSystemCoker α).isConstructible

/-- Stage `n` of `coker α` is the cokernel of the stage-`n` component. -/
def coker_stageIso {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (coker α).stage n ≅ cokernel (hom_app α n) :=
  PreservesCokernel.iso
    ((CategoryTheory.evaluation ℕᵒᵖ (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})).obj (op n)) (hom α)

/-- The cokernel system is the functor-category cokernel of the underlying morphism. -/
theorem coker_spec {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    (coker α).system = cokernel (hom α) := rfl

/-- The cokernel projection `G ⟶ coker α`. -/
def cokerπ {F G : ZEllSheaf X ℓ} (α : Hom F G) : Hom G (coker α) :=
  homMk (cokernel.π (hom α))

/-- Stage components of `cokerπ` are the stagewise cokernel projections. -/
theorem cokerπ_app {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    hom_app (cokerπ α) n = cokernel.π (hom_app α n) ≫ (coker_stageIso α n).inv := by
  apply (cancel_mono (coker_stageIso α n).hom).1
  change (hom (homMk (cokernel.π (hom α)))).app (op n) ≫ (coker_stageIso α n).hom =
    (cokernel.π ((hom α).app (op n)) ≫ (coker_stageIso α n).inv) ≫
      (coker_stageIso α n).hom
  rw [hom_homMk]
  dsimp only [coker_stageIso, coker, ofSystem, system, stage, hom_app]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact PreservesCokernel.π_iso_hom
    (G := (CategoryTheory.evaluation ℕᵒᵖ
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})).obj (op n)) (f := hom α)

/-- The cokernel projection composes to zero with `α`. -/
theorem coker_condition {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    α ≫ cokerπ α = 0 := by
  apply (homEquiv _ _).injective
  change hom α ≫ cokernel.π (hom α) = 0
  exact cokernel.condition _

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
