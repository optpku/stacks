module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.LimitQuotient
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Kernels of coherent formal modules

For a map of coherent formal modules, take its kernel on inverse-limit sheaves and quotient
by successive ideal powers. On an affine open this is the system `K / I ^ n K`, where `K` is
the kernel of the corresponding map of finite modules over the completed ring. This is also
the stable-quotient construction in Stacks tag 087X; the system of stagewise kernels generally
fails the formal-module quotient condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open SheafOfModules.RingedSite SheafOfModules.RingedSite.IdealSheaf
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- Restriction carries an ideal power into the corresponding section ideal power. -/
private theorem restrict_power_mem {U V : X.Opens} (i : V ⟶ U) (m : ℕ)
    {r : Γ(X, U)} (hr : r ∈ sections I.toSubobject (op U) ^ m) :
    X.sheaf.obj.map i.op r ∈ sections I.toSubobject (op V) ^ m := by
  apply Ideal.le_comap_pow _ _
    ((pow_le_pow_left' (sections_le_comap I.toSubobject i.op) m) hr)

/-- A tensor section is locally a sum of pure tensors; vanishing may be checked there. -/
private theorem tensor_smul_eq_zero_of_pure {A B M : X.Modules}
    (b : tensorObj A B ⟶ M) (U : X.Opens) (r : Γ(X, U))
    (h : ∀ (V : X.Opens) (i : V ⟶ U) (x : A.val.obj (op V))
      (y : B.val.obj (op V)),
      X.sheaf.obj.map i.op r • b.val.app (op V) (tensorSection X.sheaf (op V) x y) = 0)
    (z : (tensorObj A B).val.obj (op U)) :
    r • b.val.app (op U) z = 0 := by
  let c := tensorSectionComparison X.sheaf A B
  letI := tensorSectionComparison_locallySurjective X.sheaf A B
  have hs := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map c) z
  apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
  intro p hp
  obtain ⟨V, i, hi, hpV⟩ := hs p hp
  obtain ⟨t, ht⟩ := hi
  refine ⟨V, leOfHom i, hpV, ?_⟩
  change M.val.map i.op (r • b.val.app (op U) z) = M.val.map i.op 0
  rw [M.val.map_smul, map_zero, ← PresheafOfModules.naturality_apply]
  change X.sheaf.obj.map i.op r • b.val.app (op V) ((tensorObj A B).val.map i.op z) = 0
  change c.app (op V) t = (tensorObj A B).val.map i.op z at ht
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact h V i x y
  | add x y hx hy =>
      rw [map_add, map_add, smul_add, hx, hy, add_zero]

/-- Sectionwise ideal-power annihilation kills the sheaf tensor-power action. -/
private theorem powerAction_eq_zero_of_annihilation (M : X.Modules) (n : ℕ)
    (h : ∀ (U : X.Opens) (r : Γ(X, U)),
      r ∈ sections I.toSubobject (op U) ^ n → ∀ x : M.val.obj (op U), r • x = 0) :
    powerAction.{u, u, u} I.toSubobject M n = 0 := by
  have aux : ∀ k m : ℕ, k + m = n → ∀ (U : X.Opens) (r : Γ(X, U)),
      r ∈ sections I.toSubobject (op U) ^ m →
      ∀ z, r • (powerAction.{u, u, u} I.toSubobject M k).val.app (op U) z = 0 := by
    intro k
    induction k with
    | zero =>
        intro m hm U r hr z
        have hm' : m = n := by omega
        subst m
        exact h U r hr _
    | succ k ih =>
        intro m hm U r hr z
        let P := TensorPower.sheaf X.sheaf I.toModule k
        let b : tensorObj I.toModule (tensorObj P M) ⟶ M :=
          (I.toModule ◁ powerAction.{u, u, u} I.toSubobject M k) ≫ action I.toSubobject M
        change r • b.val.app (op U)
          ((α_ I.toModule P M).hom.val.app (op U) z) = 0
        apply tensor_smul_eq_zero_of_pure
        intro V i s t
        let rV : Γ(X, V) := X.sheaf.obj.map i.op r
        have hrV : rV ∈ sections I.toSubobject (op V) ^ m :=
          restrict_power_mem (I := I) i m hr
        let q : Γ(X, V) := SheafOfModules.Subobject.inclusionApp I.toSubobject (op V) s
        have hs : q ∈ sections I.toSubobject (op V) :=
          inclusionApp_mem_sections I.toSubobject (op V) s
        let a := (((unitIsoTensorUnit (J := Opens.grothendieckTopology X)
          (𝒪 := X.sheaf) ▷ᵢ M) ≪≫ λ_ M).hom.val.app (op V)).hom
        let φ := a.comp (tensorSectionRight X.sheaf (F := unitModule _ X.sheaf)
          (G := M) (op V) (1 : Γ(X, V)))
        have hscalar (q : Γ(X, V)) (x : M.val.obj (op V)) :
            a (tensorSection X.sheaf (op V) q x) = q • φ x := by
          exact (congrArg a (LimitQuotient.tensorSection_one_smul (O₁ := X.sheaf) M (op V) q x)).trans
            (a.map_smul q _)
        have ht : (I.toModule ◁ powerAction.{u, u, u} I.toSubobject M k).val.app (op V)
            (tensorSection X.sheaf (op V) s t) =
            tensorSection X.sheaf (op V) s
              ((powerAction.{u, u, u} I.toSubobject M k).val.app (op V) t) := by
          simpa using tensorSection_naturality X.sheaf (𝟙 I.toModule)
            (powerAction.{u, u, u} I.toSubobject M k) (op V) s t
        change X.sheaf.obj.map i.op r • (action I.toSubobject M).val.app (op V)
          ((I.toModule ◁ powerAction.{u, u, u} I.toSubobject M k).val.app (op V)
            (tensorSection X.sheaf (op V) s t)) = 0
        rw [ht]
        have hz := ih (m + 1) (by omega) V
          (rV * q)
          (by rw [pow_succ]; exact Ideal.mul_mem_mul hrV hs) t
        calc
          _ = rV • a (tensorSection X.sheaf (op V)
              (q)
              ((powerAction.{u, u, u} I.toSubobject M k).val.app (op V) t)) :=
            congrArg (fun y ↦ rV • y)
              (LimitQuotient.action_tensorSection I.toSubobject M (op V) s _)
          _ = rV •
              (q •
                φ ((powerAction.{u, u, u} I.toSubobject M k).val.app (op V) t)) :=
            congrArg (fun y ↦ rV • y) (hscalar _ _)
          _ = φ ((rV *
              q) •
                (powerAction.{u, u, u} I.toSubobject M k).val.app (op V) t) := by
            exact (smul_smul rV q _).trans (φ.map_smul (rV * q) _).symm
          _ = 0 := by rw [hz, map_zero]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (powerAction.{u, u, u} I.toSubobject M n).val.app U z = 0
  simpa only [one_smul] using aux n 0 (by omega) U.unop 1 (by simp) z

/-- The ideal power acts trivially on the projection to the corresponding formal stage. -/
theorem powerAction_stageProjection (F : CoherentFormalModules X I) (n : ℕ) :
    powerAction.{u, u, u} I.toSubobject (limitModule F) n ≫ stageProjection F n = 0 := by
  let M := (F.obj.obj (op n)).obj
  have hann : ∀ (U : X.Opens) (r : Γ(X, U)),
      r ∈ sections I.toSubobject (op U) ^ n → ∀ x : M.val.obj (op U), r • x = 0 := by
    intro U r hr x
    apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
    intro p hp
    obtain ⟨V, hV, hpV, hVU⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hp
    refine ⟨V, hVU, hpV, ?_⟩
    change M.val.map (homOfLE hVU).op (r • x) = M.val.map (homOfLE hVU).op 0
    rw [M.val.map_smul, map_zero]
    have hrV := restrict_power_mem (I := I) (homOfLE hVU) n hr
    rw [LimitQuotient.ideal_sections_eq I ⟨V, hV⟩] at hrV
    have hz := Submodule.smul_mem_smul hrV
      (Submodule.mem_top : M.val.map (homOfLE hVU).op x ∈ (⊤ : Submodule Γ(X, V) (M.val.obj (op V))))
    rw [F.property.1 n ⟨V, hV⟩] at hz
    exact hz
  rw [← powerAction_naturality I.toSubobject n
    (stageProjection F n),
    powerAction_eq_zero_of_annihilation M n hann, comp_zero]

/-- The canonical comparison from the quotient of the inverse limit to the formal stage. -/
def quotientComparison (F : CoherentFormalModules X I) (n : ℕ) :
    PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n ⟶
      (F.obj.obj (op n)).obj :=
  cokernel.desc (powerAction.{u, u, u} I.toSubobject (limitModule F) n)
    (stageProjection F n) (powerAction_stageProjection F n)

/-- The quotient comparison carries the canonical quotient projection to the limit projection. -/
@[reassoc (attr := simp)]
theorem projection_quotientComparison (F : CoherentFormalModules X I) (n : ℕ) :
    PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitModule F) n ≫
        quotientComparison F n = stageProjection F n := by
  exact cokernel.π_desc _ _ _

private theorem moduleHom_ext_affine {M N : X.Modules} (f g : M ⟶ N)
    (h : ∀ U : X.affineOpens, ∀ x : M.val.obj (op U.1),
      f.val.app (op U.1) x = g.val.app (op U.1) x) : f = g := by
  apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext M.val.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N) (Scheme.AffineSheaf.affineBasis X)
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  exact h U x

/-- Recursive affine lifting is a left inverse to the canonical quotient comparison. -/
@[reassoc (attr := simp)]
theorem quotientComparisonInv_comp [IsNoetherian X]
    (F : CoherentFormalModules X I) (n : ℕ) :
    quotientComparisonInv F n ≫ quotientComparison F n = 𝟙 _ := by
  apply moduleHom_ext_affine
  intro U x
  change (quotientComparison F n).val.app (op U.1)
    ((quotientComparisonInv F n).val.app (op U.1) x) = x
  rw [quotientComparisonInv_affine_apply, LimitQuotient.affineInvFun_eq_projection_lift]
  change (PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitModule F) n ≫
    quotientComparison F n).val.app (op U.1) (LimitQuotient.affineLift F U n x) = x
  rw [projection_quotientComparison, LimitQuotient.affineLift_projection]

/-- Recursive affine lifting is a right inverse to the canonical quotient comparison. -/
@[reassoc (attr := simp)]
theorem quotientComparison_comp_inv [IsNoetherian X]
    (F : CoherentFormalModules X I) (n : ℕ) :
    quotientComparison F n ≫ quotientComparisonInv F n = 𝟙 _ := by
  apply (cancel_epi (PowerQuotientModule.projection.{u, u, u}
    I.toSubobject (limitModule F) n)).mp
  rw [← Category.assoc, projection_quotientComparison, Category.comp_id]
  apply moduleHom_ext_affine
  intro U x
  change (quotientComparisonInv F n).val.app (op U.1)
    ((stageProjection F n).val.app (op U.1) x) = _
  rw [quotientComparisonInv_affine_apply]
  exact LimitQuotient.affineInvFun_eq_of_lift F U n _ x rfl

/-- The canonical comparison with its explicit recursive inverse. Neither map
is obtained by choosing an inverse from an isomorphism certificate. -/
def quotientComparisonIso [IsNoetherian X] (F : CoherentFormalModules X I) (n : ℕ) :
    PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitModule F) n ≅
      (F.obj.obj (op n)).obj where
  hom := quotientComparison F n
  inv := quotientComparisonInv F n
  hom_inv_id := quotientComparison_comp_inv F n
  inv_hom_id := quotientComparisonInv_comp F n

/-- The explicit isomorphism retains the canonical forward comparison. -/
@[simp]
theorem quotientComparisonIso_hom [IsNoetherian X]
    (F : CoherentFormalModules X I) (n : ℕ) :
    (quotientComparisonIso F n).hom = quotientComparison F n := rfl

/-- Its inverse is the implemented recursive affine lifting map. -/
@[simp]
theorem quotientComparisonIso_inv [IsNoetherian X]
    (F : CoherentFormalModules X I) (n : ℕ) :
    (quotientComparisonIso F n).inv = quotientComparisonInv F n := rfl

/-- A coherent formal module is recovered from the ideal-power quotients of its inverse limit.
The inverse is supplied explicitly by recursive affine lifting. -/
instance quotientComparison_isIso [IsNoetherian X] (F : CoherentFormalModules X I) (n : ℕ) :
    IsIso (quotientComparison F n) :=
  (quotientComparisonIso F n).isIso_hom

/-- The tensor-power action has precisely the stage-projection kernel as
its sheaf image. This follows in the abelian category of module sheaves,
without any sectionwise right-exactness assertion. -/
theorem image_powerAction_eq_kernel_stageProjection [IsNoetherian X]
    (F : CoherentFormalModules X I) (n : ℕ) :
    imageSubobject (powerAction.{u, u, u} I.toSubobject (limitModule F) n) =
      kernelSubobject (stageProjection F n) := by
  let S := ShortComplex.mk
    (powerAction.{u, u, u} I.toSubobject (limitModule F) n)
    (stageProjection F n) (powerAction_stageProjection F n)
  apply S.exact_iff_image_eq_kernel.mp
  apply S.exact_iff_kernel_ι_comp_cokernel_π_zero.mpr
  change Limits.kernel.ι (stageProjection F n) ≫
    PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitModule F) n = 0
  have hp : stageProjection F n ≫ quotientComparisonInv F n =
      PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitModule F) n := by
    rw (config := { transparency := .all }) [← projection_quotientComparison F n, Category.assoc,
      quotientComparison_comp_inv, Category.comp_id]
  rw [← hp, ← Category.assoc, Limits.kernel.condition, zero_comp]

namespace LimitQuotient

/-- Lift an affine stage section to a specified higher stage by taking the
corresponding coordinate of the existing compatible limit lift. The recursive
choices use only the proved `positive_step_surjective` certificate. -/
def affineStageLift (F : CoherentFormalModules X I) (U : X.affineOpens)
    (m n : ℕ) (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    (F.obj.obj (op m)).obj.val.obj (op U.1) :=
  (stageProjection F m).val.app (op U.1) (affineLift F U n x)

/-- The higher-stage lift has the prescribed image under the actual transition. -/
theorem affineStageLift_projection (F : CoherentFormalModules X I) (U : X.affineOpens)
    {m n : ℕ} (h : n ≤ m) (x : (F.obj.obj (op n)).obj.val.obj (op U.1)) :
    (F.obj.map (homOfLE h).op).hom.val.app (op U.1)
      (affineStageLift F U m n x) = x := by
  have hw := limit.w (moduleSystem F) (homOfLE h).op
  have he := congrArg (fun f : limitModule F ⟶ (F.obj.obj (op n)).obj ↦
    f.val.app (op U.1) (affineLift F U n x)) hw
  exact he.trans (affineLift_projection F U n x)

/-- The algebraic quotient of affine limit sections agrees with sections of
the sheaf quotient. Both directions come from the explicit stage comparisons. -/
def affineQuotientSheafEquiv [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    ((limitModule F).val.obj (op U.1) ⧸
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1)
        ((limitModule F).val.obj (op U.1)))) ≃ₗ[Γ(X, U.1)]
      (PowerQuotientModule.stage.{u, u, u} I.toSubobject
        (limitModule F) n).val.obj (op U.1) :=
  (affineQuotientStageEquiv F U n).trans
    (((SheafOfModules.evaluation X.ringCatSheaf (op U.1)).mapIso
      (quotientComparisonIso F n)).symm.toLinearEquiv)

/-- The forward affine isomorphism is the existing canonical quotient map,
so this comparison is anchored to the sheaf quotient projection. -/
@[simp]
theorem affineQuotientSheafEquiv_toLinearMap [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ) :
    (affineQuotientSheafEquiv F U n).toLinearMap =
      affineQuotientToSheafQuotient F U n := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change (quotientComparisonInv F n).val.app (op U.1)
    ((stageProjection F n).val.app (op U.1) y) = _
  rw [quotientComparisonInv_affine_apply]
  exact affineInvFun_eq_of_lift F U n _ y rfl

/-- The inverse sends a sheaf quotient section to the algebraic class of a
recursive lift of its canonical stage image. -/
theorem affineQuotientSheafEquiv_symm_apply [IsNoetherian X]
    (F : CoherentFormalModules X I) (U : X.affineOpens) (n : ℕ)
    (x : (PowerQuotientModule.stage.{u, u, u} I.toSubobject
      (limitModule F) n).val.obj (op U.1)) :
    (affineQuotientSheafEquiv F U n).symm x =
      Submodule.Quotient.mk (affineLift F U n
        ((quotientComparison F n).val.app (op U.1) x)) := rfl

end LimitQuotient

namespace Kernel

variable {F G : CoherentFormalModules X I} (f : F ⟶ G)

/-- The module sheaf kernel of the induced map on inverse limits. This sheaf need not be
coherent over the original scheme; its ideal-power quotients are coherent. -/
abbrev limitKernel : X.Modules :=
  Limits.kernel ((limitFunctor I).map f)

/-- The module sheaf underlying stage `n` of the internal kernel. -/
abbrev Stage (n : ℕ) : X.Modules :=
  PowerQuotientModule.stage.{u, u, u} I.toSubobject (limitKernel f) n

section LimitLift

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

/-- A map killed by `f` induces a map into the kernel on inverse limits. -/
theorem limitMap_condition (w : g ≫ f = 0) : (limitFunctor I).map g ≫ (limitFunctor I).map f = 0 := by
  rw [← Functor.map_comp, w, limitFunctor_map_zero]

/-- The induced map on limit-module kernels, defined by the ordinary module-sheaf kernel lift. -/
def moduleLift : limitModule H ⟶ limitKernel f :=
  Limits.kernel.lift ((limitFunctor I).map f) ((limitFunctor I).map g)
    (limitMap_condition f g w)

end LimitLift

/-- The ideal-power quotients of the limit kernel are coherent. -/
theorem stage_isCoherent [IsNoetherian X] (n : ℕ) : (Stage f n).IsCoherent := sorry

variable [IsNoetherian X]

/-- Stage `n` of the internal kernel, bundled as a coherent module sheaf. -/
def stage (n : ℕ) : RingedSpace.Coh X.toRingedSpace :=
  ⟨Stage f n, stage_isCoherent f n⟩

/-- The transition between successive ideal-power quotients of the limit kernel. -/
def step (n : ℕ) : stage f (n + 1) ⟶ stage f n :=
  ObjectProperty.homMk (PowerQuotientModule.step.{u, u, u} I.toSubobject (limitKernel f) n)

/-- The inverse system of ideal-power quotients of the limit kernel. -/
def system : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace) :=
  Functor.ofOpSequence (step f)

/-- The internal kernel satisfies the coherent formal module conditions. -/
theorem system_mem : IsCoherentFormalModuleSystem I (system f) := sorry

/-- The coherent formal module kernel of `f`. -/
@[stacks 087X "internal kernel object"]
def obj : CoherentFormalModules X I :=
  ⟨system f, system_mem f⟩

/-- The underlying module sheaf of an internal kernel stage is its canonical ideal-power quotient. -/
@[simp]
theorem obj_stage (n : ℕ) : ((obj f).obj.obj (op n)).obj = Stage f n := rfl

/-- The limit kernel projection factors through its quotient at the corresponding stage. -/
theorem powerAction_projection (n : ℕ) :
    powerAction.{u, u, u} I.toSubobject (limitKernel f) n ≫
        (Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n) = 0 := by
  have h := powerAction_naturality.{u, u, u} I.toSubobject n
    (Limits.kernel.ι ((limitFunctor I).map f))
  change _ ≫ powerAction.{u, u, u} I.toSubobject (limitModule F) n =
    powerAction.{u, u, u} I.toSubobject (limitKernel f) n ≫ _ at h
  rw [← Category.assoc, ← h, Category.assoc]
  exact (congrArg (fun t ↦
    ((CategoryTheory.MonoidalCategory.tensorLeft
      (SheafOfModules.RingedSite.TensorPower.sheaf X.sheaf
        I.toModule n)).map
          (Limits.kernel.ι ((limitFunctor I).map f))) ≫ t)
      (powerAction_stageProjection F n)).trans (comp_zero)

/-- The canonical map from an internal kernel stage into the source stage. -/
def stageι (n : ℕ) : stage f n ⟶ F.obj.obj (op n) :=
  ObjectProperty.homMk
    (cokernel.desc (powerAction.{u, u, u} I.toSubobject (limitKernel f) n)
      (Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n)
      (powerAction_projection f n))

/-- The stage inclusions commute with inverse-system transitions. -/
theorem stageι_naturality (n : ℕ) :
    (system f).stepMap n ≫ stageι f n =
      stageι f (n + 1) ≫ F.obj.stepMap n := sorry

/-- The natural map from the internal kernel system into the source system. -/
def systemι : system f ⟶ F.obj :=
  NatTrans.ofOpSequence (stageι f) (stageι_naturality f)

/-- The inclusion of the internal kernel into its source formal module. -/
@[stacks 087X "internal kernel inclusion"]
def ι : obj f ⟶ F :=
  ObjectProperty.homMk (systemι f)

/-- The component of the internal kernel inclusion is the canonical stage inclusion. -/
@[simp]
theorem ι_app (n : ℕ) : ((ι f).hom.app (op n)).hom = (stageι f n).hom := rfl

/-- The kernel inclusion followed by the original map is zero. -/
@[reassoc (attr := simp)]
theorem condition : ι f ≫ f = 0 := sorry

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

/-- The universal lift at a formal stage. Recursive affine lifting identifies the source stage
with its limit quotient before applying the quotient of the limit-kernel lift. -/
def stageLift (n : ℕ) : H.obj.obj (op n) ⟶ stage f n :=
  ObjectProperty.homMk
    (quotientComparisonInv H n ≫
      PowerQuotientModule.map.{u, u, u} I.toSubobject (moduleLift f g w) n)

/-- Stage lifts commute with inverse-system transitions. -/
theorem stageLift_naturality (n : ℕ) :
    H.obj.stepMap n ≫ stageLift f g w n =
      stageLift f g w (n + 1) ≫ (system f).stepMap n := sorry

/-- The universal lift as a map of inverse systems. -/
def systemLift : H.obj ⟶ system f :=
  NatTrans.ofOpSequence (stageLift f g w) (stageLift_naturality f g w)

/-- The universal lift into the internal formal-module kernel. -/
@[stacks 087X "internal kernel universal lift"]
def lift : H ⟶ obj f :=
  ObjectProperty.homMk (systemLift f g w)

/-- The component of the universal lift is the canonical quotient of the limit-module lift. -/
@[simp]
theorem lift_app (n : ℕ) : ((lift f g w).hom.app (op n)).hom = (stageLift f g w n).hom := rfl

/-- The universal lift factors the given map. -/
@[reassoc (attr := simp)]
theorem lift_ι : lift f g w ≫ ι f = g := sorry

/-- A map into the internal kernel is determined by its composition with the inclusion. -/
theorem lift_unique (m : H ⟶ obj f) (hm : m ≫ ι f = g) :
    m = lift f g w := sorry

/-- The kernel fork carries the explicit universal lift. -/
@[stacks 087X "internal kernel universal property"]
def isLimit : IsLimit (KernelFork.ofι (ι f) (condition f)) :=
  KernelFork.IsLimit.ofι (ι f) (condition f) (lift f) (lift_ι f) (lift_unique f)

/-- The stage projection from the limit kernel agrees with the kernel-stage inclusion. -/
@[reassoc (attr := simp)]
theorem projection_stageι (n : ℕ) :
    PowerQuotientModule.projection.{u, u, u} I.toSubobject (limitKernel f) n ≫ (stageι f n).hom =
      Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n := by
  exact cokernel.π_desc _ _ _

end Kernel

/-- Coherent formal modules have internal kernels. The inclusion into all inverse systems
of coherent sheaves generally does not preserve these kernels. -/
instance hasKernels [IsNoetherian X] (I : X.IdealSheafData) : HasKernels (CoherentFormalModules X I) where
  has_limit f := ⟨⟨⟨KernelFork.ofι (Kernel.ι f) (Kernel.condition f), Kernel.isLimit f⟩⟩⟩

end AlgebraicGeometry.Scheme.CoherentFormalModules
