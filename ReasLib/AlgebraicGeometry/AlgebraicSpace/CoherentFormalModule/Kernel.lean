module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Preadditive.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CoherentFormalModule.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealPower.Quotient

/-!
# Internal kernels of coherent formal modules
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace CoherentFormalModules

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {I : IdealSubobject X}

/-- The module-sheaf inverse system underlying a coherent formal module. -/
abbrev moduleSystem (F : CoherentFormalModules X I) : SequentialInverseSystem X.Modules :=
  F.obj ⋙ Coh.inclusion X

/-- The inverse-limit module sheaf of a coherent formal module. -/
abbrev limitModule (F : CoherentFormalModules X I) : X.Modules :=
  limit (moduleSystem F)

/-- The canonical projection of the limit module onto a formal stage. -/
abbrev stageProjection (F : CoherentFormalModules X I) (n : ℕ) :
    limitModule F ⟶ (F.obj.obj (op n)).obj :=
  limit.π (moduleSystem F) (op n)

/-- Taking inverse limits of the underlying module sheaves is functorial. -/
def limitFunctor (I : IdealSubobject X) : CoherentFormalModules X I ⥤ X.Modules :=
  (IsCoherentFormalModuleSystem I).ι ⋙
    (Functor.whiskeringRight ℕᵒᵖ (Coh X) X.Modules).obj (Coh.inclusion X) ⋙ lim

/-- The ideal power vanishes on the projection to the corresponding formal stage. -/
theorem idealPower_stageProjection (F : CoherentFormalModules X I) (n : ℕ) :
    (Modules.idealPowerProductSubobject I (limitModule F) n).arrow ≫ stageProjection F n = 0 := by
  rw [Modules.idealPowerProductHom_arrow I (stageProjection F n) n]
  have hzero :
      (Modules.idealPowerProductSubobject I (F.obj.obj (op n)).obj n).arrow = 0 := by
    rw [F.property.1 n]
    exact Subobject.bot_arrow
  rw [hzero, comp_zero]

/-- The canonical comparison from a limit-module quotient to a formal stage. -/
def quotientComparison (F : CoherentFormalModules X I) (n : ℕ) :
    idealPowerQuotient I (limitModule F) n ⟶ (F.obj.obj (op n)).obj :=
  cokernel.desc (Modules.idealPowerProductSubobject I (limitModule F) n).arrow
    (stageProjection F n) (idealPower_stageProjection F n)

/-- Noetherian coherent formal modules are recovered from their limit-module quotients. -/
instance quotientComparison_isIso [IsNoetherian X] [IsQuasiCoherent I]
    (F : CoherentFormalModules X I) (n : ℕ) : IsIso (quotientComparison F n) := sorry

/-- The quotient comparison carries the quotient projection to the limit projection. -/
@[reassoc (attr := simp)]
theorem projection_quotientComparison (F : CoherentFormalModules X I) (n : ℕ) :
    idealPowerQuotient.projection I (limitModule F) n ≫ quotientComparison F n =
      stageProjection F n := by
  exact cokernel.π_desc _ _ _

namespace Kernel

variable {F G : CoherentFormalModules X I} (f : F ⟶ G)

/-- The ordinary module-sheaf kernel of the map on inverse limits. -/
abbrev limitKernel : X.Modules := Limits.kernel ((limitFunctor I).map f)

/-- The module sheaf underlying an internal kernel stage. -/
abbrev Stage (n : ℕ) : X.Modules := idealPowerQuotient I (limitKernel f) n

section LimitLift

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

/-- A zero composite remains zero after taking inverse limits. -/
theorem limitMap_condition (w : g ≫ f = 0) :
    (limitFunctor I).map g ≫ (limitFunctor I).map f = 0 := by
  rw [← Functor.map_comp, w]
  change lim.map _ = 0
  exact Functor.map_zero lim _ _

/-- The ordinary module-sheaf kernel lift on inverse limits. -/
def moduleLift : limitModule H ⟶ limitKernel f :=
  Limits.kernel.lift ((limitFunctor I).map f) ((limitFunctor I).map g)
    (limitMap_condition f g w)

end LimitLift

/-- Quotients of the limit kernel are coherent for a quasi-coherent ideal on a Noetherian space. -/
theorem stage_isCoherent [IsNoetherian X] [IsQuasiCoherent I] (n : ℕ) :
    (Stage f n).IsCoherent := sorry

variable [IsNoetherian X] [IsQuasiCoherent I]

/-- The internal kernel stage as a coherent module. -/
def stage (n : ℕ) : Coh X := ⟨Stage f n, stage_isCoherent f n⟩

/-- The successor transition of the internal kernel. -/
def step (n : ℕ) : stage f (n + 1) ⟶ stage f n :=
  ObjectProperty.homMk (idealPowerQuotient.step I (limitKernel f) n)

/-- The inverse system of ideal-power quotients of the limit kernel. -/
def system : SequentialInverseSystem (Coh X) := Functor.ofOpSequence (step f)

/-- The quotient system of the limit kernel is a coherent formal module. -/
theorem system_mem : IsCoherentFormalModuleSystem I (system f) := sorry

/-- The internal formal-module kernel. Étale locally its stages are K / I^n K over the completion. -/
@[stacks 089P "internal kernel object"]
def obj : CoherentFormalModules X I := ⟨system f, system_mem f⟩

/-- The underlying sheaf of a kernel stage is the canonical quotient of the limit kernel. -/
@[simp]
theorem obj_stage (n : ℕ) : ((obj f).obj.obj (op n)).obj = Stage f n := rfl

/-- The limit-kernel projection factors through its corresponding quotient. -/
theorem idealPower_projection (n : ℕ) :
    (Modules.idealPowerProductSubobject I (limitKernel f) n).arrow ≫
      (Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n) = 0 := by
  have h := Modules.idealPowerProductHom_arrow I
    (Limits.kernel.ι ((limitFunctor I).map f)) n
  calc
    _ = (Modules.idealPowerProductHom I
        (Limits.kernel.ι ((limitFunctor I).map f)) n ≫
        (Modules.idealPowerProductSubobject I (limitModule F) n).arrow) ≫
        stageProjection F n := congrArg (fun q ↦ q ≫ stageProjection F n) h
    _ = Modules.idealPowerProductHom I
        (Limits.kernel.ι ((limitFunctor I).map f)) n ≫
        ((Modules.idealPowerProductSubobject I (limitModule F) n).arrow ≫
          stageProjection F n) := Category.assoc _ _ _
    _ = Modules.idealPowerProductHom I
        (Limits.kernel.ι ((limitFunctor I).map f)) n ≫ 0 :=
      congrArg (fun q ↦ Modules.idealPowerProductHom I
        (Limits.kernel.ι ((limitFunctor I).map f)) n ≫ q)
        (idealPower_stageProjection F n)
    _ = 0 := comp_zero

/-- The inclusion of an internal kernel stage into the corresponding source stage. -/
def stageι (n : ℕ) : stage f n ⟶ F.obj.obj (op n) :=
  ObjectProperty.homMk
    (cokernel.desc (Modules.idealPowerProductSubobject I (limitKernel f) n).arrow
      (Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n)
      (idealPower_projection f n))

/-- Stage inclusions commute with inverse-system transitions. -/
theorem stageι_naturality (n : ℕ) :
    (system f).stepMap n ≫ stageι f n = stageι f (n + 1) ≫ F.obj.stepMap n := by
    have hsys : (system f).stepMap n = step f n :=
      Functor.ofOpSequence_map_homOfLE_succ (step f) n
    rw [hsys]
    apply ObjectProperty.hom_ext
    apply (cancel_epi (idealPowerQuotient.projection I (limitKernel f) (n + 1))).1
    change
      (idealPowerQuotient.projection I (limitKernel f) (n + 1) ≫
          idealPowerQuotient.step I (limitKernel f) n) ≫ (stageι f n).hom =
        idealPowerQuotient.projection I (limitKernel f) (n + 1) ≫
          (stageι f (n + 1)).hom ≫ (F.obj.stepMap n).hom
    dsimp only [stageι]
    simp only [Category.assoc, idealPowerQuotient.projection_step,
      cokernel.π_desc]
    have h :
        stageProjection F (n + 1) ≫ (F.obj.stepMap n).hom =
          stageProjection F n :=
      limit.w (moduleSystem F) (homOfLE (Nat.le_add_right n 1)).op
    have h' :
        Limits.kernel.ι ((limitFunctor I).map f) ≫
            (stageProjection F (n + 1) ≫ (F.obj.stepMap n).hom) =
          Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n :=
      congrArg (fun q : limitModule F ⟶ (F.obj.obj (op n)).obj ↦
        Limits.kernel.ι ((limitFunctor I).map f) ≫ q) h
    convert h'.symm using 1 <;> simp [Category.assoc]

/-- The inclusion of the internal kernel as a map of inverse systems. -/
def systemι : system f ⟶ F.obj :=
  NatTrans.ofOpSequence (stageι f) (stageι_naturality f)

/-- The internal kernel inclusion into its source formal module. -/
@[stacks 089P "internal kernel inclusion"]
def ι : obj f ⟶ F := ObjectProperty.homMk (systemι f)

/-- The component of the kernel inclusion is its canonical stage inclusion. -/
@[simp]
theorem ι_app (n : ℕ) : ((ι f).hom.app (op n)).hom = (stageι f n).hom := rfl

/-- The internal kernel inclusion is killed by the original map. -/
@[reassoc (attr := simp)]
theorem condition : ι f ≫ f = 0 := by
  apply ObjectProperty.hom_ext
  change systemι f ≫ f.hom = 0
  apply NatTrans.ext
  funext j
  obtain ⟨n⟩ := j
  apply ObjectProperty.hom_ext
  change (stageι f n).hom ≫ (f.hom.app (op n)).hom = 0
  apply (cancel_epi (idealPowerQuotient.projection I (limitKernel f) n)).1
  change
    (idealPowerQuotient.projection I (limitKernel f) n ≫ (stageι f n).hom) ≫
      (f.hom.app (op n)).hom =
      idealPowerQuotient.projection I (limitKernel f) n ≫ 0
  dsimp only [stageι]
  simp only [Category.assoc, cokernel.π_desc]
  have hmap :
      (limitFunctor I).map f ≫ stageProjection G n =
        stageProjection F n ≫ (f.hom.app (op n)).hom := by
    change
      lim.map
          (((Functor.whiskeringRight ℕᵒᵖ (Coh X) X.Modules).obj
            (Coh.inclusion X)).map f.hom) ≫
          limit.π (moduleSystem G) (op n) =
        limit.π (moduleSystem F) (op n) ≫ (f.hom.app (op n)).hom
    exact limMap_π _ _
  calc
    _ = Limits.kernel.ι ((limitFunctor I).map f) ≫
        (stageProjection F n ≫ (f.hom.app (op n)).hom) := by
      simp
    _ = Limits.kernel.ι ((limitFunctor I).map f) ≫
        ((limitFunctor I).map f ≫ stageProjection G n) :=
      congrArg (fun q ↦ Limits.kernel.ι ((limitFunctor I).map f) ≫ q) hmap.symm
    _ = 0 := by
      rw [← Category.assoc, Limits.kernel.condition, zero_comp]

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

/-- The stage lift is the quotient of the limit-module lift, through the canonical comparison. -/
def stageLift (n : ℕ) : H.obj.obj (op n) ⟶ stage f n :=
  ObjectProperty.homMk
    (inv (quotientComparison H n) ≫ idealPowerQuotient.map I (moduleLift f g w) n)

/-- Universal stage lifts commute with inverse-system transitions. -/
theorem stageLift_naturality (n : ℕ) :
    H.obj.stepMap n ≫ stageLift f g w n =
      stageLift f g w (n + 1) ≫ (system f).stepMap n := by
  have hcomparison : quotientComparison H (n + 1) ≫ (H.obj.stepMap n).hom =
      idealPowerQuotient.step I (limitModule H) n ≫ quotientComparison H n := by
    apply (cancel_epi (idealPowerQuotient.projection I (limitModule H) (n + 1))).1
    have hprojection : stageProjection H (n + 1) ≫ (H.obj.stepMap n).hom =
        stageProjection H n :=
      limit.w (moduleSystem H) (homOfLE (Nat.le_add_right n 1)).op
    simp only [quotientComparison, idealPowerQuotient.step,
      idealPowerQuotient.projection, cokernel.π_desc, cokernel.π_desc_assoc,
      hprojection]
  have hmap : idealPowerQuotient.map I (moduleLift f g w) (n + 1) ≫
      idealPowerQuotient.step I (limitKernel f) n =
        idealPowerQuotient.step I (limitModule H) n ≫
          idealPowerQuotient.map I (moduleLift f g w) n := by
    apply (cancel_epi (idealPowerQuotient.projection I (limitModule H) (n + 1))).1
    simp only [idealPowerQuotient.map, idealPowerQuotient.step,
      idealPowerQuotient.projection, Category.assoc,
      cokernel.π_desc, cokernel.π_desc_assoc]
  simp only [system, SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap, Functor.ofOpSequence_map_homOfLE_succ]
  apply ObjectProperty.hom_ext
  change (H.obj.stepMap n).hom ≫
      (inv (quotientComparison H n) ≫ idealPowerQuotient.map I (moduleLift f g w) n) =
    (inv (quotientComparison H (n + 1)) ≫
      idealPowerQuotient.map I (moduleLift f g w) (n + 1)) ≫
        idealPowerQuotient.step I (limitKernel f) n
  apply (cancel_epi (quotientComparison H (n + 1))).1
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, hcomparison, Category.assoc, IsIso.hom_inv_id_assoc]
  exact hmap.symm

/-- The universal lift as a map of inverse systems. -/
def systemLift : H.obj ⟶ system f :=
  NatTrans.ofOpSequence (stageLift f g w) (stageLift_naturality f g w)

/-- The universal map into the internal formal-module kernel. -/
@[stacks 089P "internal kernel universal lift"]
def lift : H ⟶ obj f := ObjectProperty.homMk (systemLift f g w)

/-- The component of the universal lift is its canonical stage lift. -/
@[simp]
theorem lift_app (n : ℕ) : ((lift f g w).hom.app (op n)).hom = (stageLift f g w n).hom := rfl

/-- The universal lift factors the given map through the kernel inclusion. -/
@[reassoc (attr := simp)]
theorem lift_ι : lift f g w ≫ ι f = g := by
  apply ObjectProperty.hom_ext
  change systemLift f g w ≫ systemι f = g.hom
  apply NatTrans.ext
  funext j
  obtain ⟨n⟩ := j
  apply ObjectProperty.hom_ext
  change (stageLift f g w n).hom ≫ (stageι f n).hom = (g.hom.app (op n)).hom
  let p := idealPowerQuotient.projection I (limitModule H) n ≫
    quotientComparison H n
  haveI : Epi p := by
    dsimp [p]
    infer_instance
  apply (cancel_epi p).1
  change
    (idealPowerQuotient.projection I (limitModule H) n ≫ quotientComparison H n) ≫
        (inv (quotientComparison H n) ≫
          idealPowerQuotient.map I (moduleLift f g w) n) ≫ (stageι f n).hom =
      (idealPowerQuotient.projection I (limitModule H) n ≫
        quotientComparison H n) ≫ (g.hom.app (op n)).hom
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  have hπ :
      idealPowerQuotient.projection I (limitKernel f) n ≫ (stageι f n).hom =
        Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n := by
    exact cokernel.π_desc _ _ _
  rw [← Category.assoc, idealPowerQuotient.projection_map, Category.assoc, hπ]
  have hlift :
      moduleLift f g w ≫ Limits.kernel.ι ((limitFunctor I).map f) =
        (limitFunctor I).map g := by
    exact Limits.kernel.lift_ι _ _ _
  rw [← Category.assoc, hlift]
  have hmap :
      (limitFunctor I).map g ≫ stageProjection F n =
        stageProjection H n ≫ (g.hom.app (op n)).hom := by
    change
      lim.map
          (((Functor.whiskeringRight ℕᵒᵖ (Coh X) X.Modules).obj
            (Coh.inclusion X)).map g.hom) ≫
          limit.π (moduleSystem F) (op n) =
        limit.π (moduleSystem H) (op n) ≫ (g.hom.app (op n)).hom
    exact limMap_π _ _
  calc
    _ = stageProjection H n ≫ (g.hom.app (op n)).hom := hmap
    _ = (idealPowerQuotient.projection I (limitModule H) n ≫
        quotientComparison H n) ≫ (g.hom.app (op n)).hom :=
      congrArg (fun q ↦ q ≫ (g.hom.app (op n)).hom)
        (projection_quotientComparison H n).symm

/-- The lift is unique among maps with the required factorization. -/
theorem lift_unique (m : H ⟶ obj f) (hm : m ≫ ι f = g) : m = lift f g w := sorry

/-- The internal kernel fork has the explicit stagewise universal lift. -/
@[stacks 089P "internal kernel universal property"]
def isLimit : IsLimit (KernelFork.ofι (ι f) (condition f)) :=
  KernelFork.IsLimit.ofι (ι f) (condition f) (lift f) (lift_ι f) (lift_unique f)

/-- The kernel-stage projection agrees with the canonical limit-kernel projection. -/
@[reassoc (attr := simp)]
theorem projection_stageι (n : ℕ) :
    idealPowerQuotient.projection I (limitKernel f) n ≫ (stageι f n).hom =
      Limits.kernel.ι ((limitFunctor I).map f) ≫ stageProjection F n := by
  exact cokernel.π_desc _ _ _

end Kernel

/-- Coherent formal modules have internal kernels; the ambient stagewise kernel need not be formal. -/
instance hasKernels [IsNoetherian X] (I : IdealSubobject X) [IsQuasiCoherent I] :
    HasKernels (CoherentFormalModules X I) where
  has_limit f := ⟨⟨⟨KernelFork.ofι (Kernel.ι f) (Kernel.condition f), Kernel.isLimit f⟩⟩⟩

end CoherentFormalModules

end AlgebraicGeometry.AlgebraicSpace
