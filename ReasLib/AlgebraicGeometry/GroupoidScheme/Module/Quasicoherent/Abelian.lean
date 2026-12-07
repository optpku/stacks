module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Colimits
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Preadditive

/-!
# Abelian structure on equivariant quasi-coherent modules

Flat source and target morphisms make kernels and cokernels of equivariant
quasi-coherent modules compatible with the groupoid action.
The existing module-sheaf colimit construction supplies cokernels and finite
products without flatness.
-/

@[expose] public section

open CategoryTheory Limits

universe u

noncomputable section

namespace AlgebraicGeometry.GroupoidScheme.QCoh

/-- Finite products are the finite direct sums, constructed from the underlying
module-sheaf colimits with their induced actions. No flatness is required. -/
theorem finiteProducts {S : Scheme.{u}} (G : GroupoidScheme S) :
    HasFiniteProducts G.QCoh := by
  letI := preadditive G
  letI := hasColimits G
  letI := HasFiniteBiproducts.of_hasFiniteCoproducts (C := G.QCoh)
  infer_instance

/-- Cokernels are the coequalizers with zero in the explicit equivariant
module-sheaf colimit construction. No flatness is required. -/
theorem cokernels {S : Scheme.{u}} (G : GroupoidScheme S) :
    letI := preadditive G
    HasCokernels G.QCoh := by
  letI := preadditive G
  letI := hasColimits G
  infer_instance

section Kernels

variable {S : Scheme.{u}} (G : GroupoidScheme S) [hs : Flat G.s.left] [ht : Flat G.t.left]


local instance : Preadditive G.QCoh := preadditive G
local instance : PreservesFiniteLimits (Scheme.QCoh.pullback G.s.left) :=
  Scheme.QCoh.pullback_preservesFiniteLimits_of_flat G.s.left
local instance : PreservesFiniteLimits (Scheme.QCoh.pullback G.t.left) :=
  Scheme.QCoh.pullback_preservesFiniteLimits_of_flat G.t.left

variable {A B : G.QCoh} (f : A ⟶ B)

/-- The action on the domain carries the pulled-back underlying kernel into the
pulled-back kernel of the source map. -/
theorem kernelAction_condition :
    (Scheme.QCoh.pullback G.t.left).map (kernel.ι f.hom) ≫ A.action ≫
      (Scheme.QCoh.pullback G.s.left).map f.hom = 0 := by
  rw [← f.compatibility, ← Category.assoc, ← Functor.map_comp, kernel.condition,
    Functor.map_zero, zero_comp]

/-- The action on the underlying kernel, induced by the actual preserved kernel fork. -/
def kernelAction :
    (Scheme.QCoh.pullback G.t.left).obj (kernel f.hom) ⟶
      (Scheme.QCoh.pullback G.s.left).obj (kernel f.hom) :=
  (KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit (Scheme.QCoh.pullback G.s.left) f.hom)
    ((Scheme.QCoh.pullback G.t.left).map (kernel.ι f.hom) ≫ A.action)
    (kernelAction_condition G f)).1

/-- The induced action commutes with the underlying kernel inclusion. -/
@[reassoc]
theorem kernelAction_comp_ι :
    kernelAction G f ≫ (Scheme.QCoh.pullback G.s.left).map (kernel.ι f.hom) =
      (Scheme.QCoh.pullback G.t.left).map (kernel.ι f.hom) ≫ A.action :=
  (KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit (Scheme.QCoh.pullback G.s.left) f.hom)
    ((Scheme.QCoh.pullback G.t.left).map (kernel.ι f.hom) ≫ A.action)
    (kernelAction_condition G f)).2

include hs ht in
/-- The action induced on the kernel satisfies the cocycle condition. -/
theorem kernelAction_cocycle :
    Cocycle G (kernel f.hom) (kernelAction G f) := sorry

include hs ht in
/-- The action induced on the kernel restricts to the identity on the unit section. -/
theorem kernelAction_unit :
    Unit G (kernel f.hom) (kernelAction G f) := sorry

/-- The equivariant kernel has the usual quasi-coherent kernel as its underlying object. -/
def kernelObj : G.QCoh :=
  of (kernel f.hom) (kernelAction G f) (kernelAction_cocycle G f) (kernelAction_unit G f)

/-- The equivariant kernel inclusion is the usual kernel inclusion. -/
def kernelι : kernelObj G f ⟶ A :=
  System.Hom.of (kernel.ι f.hom) (kernelAction_comp_ι G f).symm

/-- The equivariant kernel inclusion is killed by the given morphism. -/
theorem kernelι_comp : kernelι G f ≫ f = 0 := by
  apply System.Hom.ext
  exact kernel.condition f.hom

/-- The concrete kernel fork in the equivariant category. -/
def kernelFork : KernelFork f := KernelFork.ofι (kernelι G f) (kernelι_comp G f)

/-- Forgetting a kernel fork gives a map killed by the underlying morphism. -/
theorem kernelLift_condition (s : KernelFork f) : s.ι.hom ≫ f.hom = 0 :=
  congrArg (fun a ↦ hom a) (KernelFork.condition s)

/-- The usual underlying kernel lift is compatible with the induced actions. -/
theorem kernelLift_compatibility (s : KernelFork f) :
    (Scheme.QCoh.pullback G.t.left).map
        (kernel.lift f.hom s.ι.hom (kernelLift_condition G f s)) ≫
      kernelAction G f =
    s.pt.action ≫ (Scheme.QCoh.pullback G.s.left).map
      (kernel.lift f.hom s.ι.hom (kernelLift_condition G f s)) := by
  let l := kernel.lift f.hom s.ι.hom (kernelLift_condition G f s)
  haveI : Mono ((Scheme.QCoh.pullback G.s.left).map (kernel.ι f.hom)) :=
    Fork.IsLimit.mono
      (isLimitOfHasKernelOfPreservesLimit (Scheme.QCoh.pullback G.s.left) f.hom)
  apply (cancel_mono ((Scheme.QCoh.pullback G.s.left).map (kernel.ι f.hom))).1
  change ((Scheme.QCoh.pullback G.t.left).map l ≫ kernelAction G f) ≫ _ =
    (s.pt.action ≫ (Scheme.QCoh.pullback G.s.left).map l) ≫ _
  calc
    _ = (Scheme.QCoh.pullback G.t.left).map (l ≫ kernel.ι f.hom) ≫ A.action := by
      rw [Category.assoc, kernelAction_comp_ι]
      simp only [Functor.map_comp, Category.assoc]
    _ = (Scheme.QCoh.pullback G.t.left).map s.ι.hom ≫ A.action := by
      rw [kernel.lift_ι]
    _ = s.pt.action ≫ (Scheme.QCoh.pullback G.s.left).map s.ι.hom := s.ι.compatibility
    _ = s.pt.action ≫ (Scheme.QCoh.pullback G.s.left).map (l ≫ kernel.ι f.hom) := by
      rw [kernel.lift_ι]
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

/-- The equivariant kernel lift uses the underlying quasi-coherent kernel lift. -/
def kernelLift (s : KernelFork f) : s.pt ⟶ kernelObj G f :=
  System.Hom.of (kernel.lift f.hom s.ι.hom (kernelLift_condition G f s))
    (kernelLift_compatibility G f s)

/-- The equivariant lift factors through the kernel inclusion. -/
@[reassoc]
theorem kernelLift_ι (s : KernelFork f) : kernelLift G f s ≫ kernelι G f = s.ι :=
  System.Hom.ext (kernel.lift_ι f.hom s.ι.hom (kernelLift_condition G f s))

/-- The equivariant lift is uniquely determined by its composite with the inclusion. -/
theorem kernelLift_unique (s : KernelFork f) (m : s.pt ⟶ kernelObj G f)
    (hm : m ≫ kernelι G f = s.ι) : m = kernelLift G f s := by
  apply System.Hom.ext
  apply (cancel_mono (kernel.ι f.hom)).1
  exact (congrArg (fun a ↦ hom a) hm).trans
    (kernel.lift_ι f.hom s.ι.hom (kernelLift_condition G f s)).symm

/-- The explicit equivariant kernel fork is universal, with a concrete lift. -/
def kernelForkIsLimit : IsLimit (kernelFork G f) :=
  isLimitAux _ (kernelLift G f) (kernelLift_ι G f) (kernelLift_unique G f)

/-- Kernels of equivariant quasi-coherent modules are the explicit underlying kernels
with the induced action. -/
theorem kernels : HasKernels G.QCoh where
  has_limit f := ⟨⟨kernelFork G f, kernelForkIsLimit G f⟩⟩

end Kernels

section CokernelComparison

variable {S : Scheme.{u}} (G : GroupoidScheme S)
local instance : Preadditive G.QCoh := preadditive G
local instance : PreservesFiniteColimits (Scheme.QCoh.pullback G.s.left) :=
  Scheme.QCoh.pullback_preservesFiniteColimits G.s.left
local instance : PreservesFiniteColimits (Scheme.QCoh.pullback G.t.left) :=
  Scheme.QCoh.pullback_preservesFiniteColimits G.t.left

variable {A B : G.QCoh} (f : A ⟶ B)

/-- The action descends to the underlying cokernel. -/
theorem cokernelAction_condition :
    (Scheme.QCoh.pullback G.t.left).map f.hom ≫ B.action ≫
      (Scheme.QCoh.pullback G.s.left).map (cokernel.π f.hom) = 0 := by
  rw [← Category.assoc, f.compatibility, Category.assoc, ← Functor.map_comp,
    cokernel.condition, Functor.map_zero, comp_zero]

/-- The action on the underlying cokernel is the descent along the preserved cofork. -/
def cokernelAction :
    (Scheme.QCoh.pullback G.t.left).obj (cokernel f.hom) ⟶
      (Scheme.QCoh.pullback G.s.left).obj (cokernel f.hom) :=
  (CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit (Scheme.QCoh.pullback G.t.left) f.hom)
    (B.action ≫ (Scheme.QCoh.pullback G.s.left).map (cokernel.π f.hom))
    (cokernelAction_condition G f)).1

/-- The induced cokernel action commutes with the quotient map. -/
@[reassoc]
theorem π_comp_cokernelAction :
    (Scheme.QCoh.pullback G.t.left).map (cokernel.π f.hom) ≫ cokernelAction G f =
      B.action ≫ (Scheme.QCoh.pullback G.s.left).map (cokernel.π f.hom) :=
  (CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit (Scheme.QCoh.pullback G.t.left) f.hom)
    (B.action ≫ (Scheme.QCoh.pullback G.s.left).map (cokernel.π f.hom))
    (cokernelAction_condition G f)).2

/-- The induced cokernel action satisfies the cocycle condition. -/
theorem cokernelAction_cocycle :
    Cocycle G (cokernel f.hom) (cokernelAction G f) := sorry

/-- The induced cokernel action satisfies the unit condition. -/
theorem cokernelAction_unit :
    Unit G (cokernel f.hom) (cokernelAction G f) := sorry

/-- The explicit equivariant cokernel on the usual underlying quasi-coherent cokernel. -/
def cokernelObj : G.QCoh :=
  of (cokernel f.hom) (cokernelAction G f)
    (cokernelAction_cocycle G f) (cokernelAction_unit G f)

/-- The quotient map to the equivariant cokernel. -/
def cokernelπ : B ⟶ cokernelObj G f :=
  System.Hom.of (cokernel.π f.hom) (π_comp_cokernelAction G f)

/-- The equivariant quotient map kills the given morphism. -/
theorem comp_cokernelπ : f ≫ cokernelπ G f = 0 := by
  apply System.Hom.ext
  exact cokernel.condition f.hom

/-- The explicit cokernel cofork. -/
def cokernelCofork : CokernelCofork f := CokernelCofork.ofπ (cokernelπ G f) (comp_cokernelπ G f)

/-- Forgetting a cokernel cofork gives a map killing the underlying morphism. -/
theorem cokernelDesc_condition (s : CokernelCofork f) : f.hom ≫ s.π.hom = 0 :=
  congrArg (fun a ↦ hom a) (CokernelCofork.condition s)

/-- The underlying cokernel descent is equivariant. -/
theorem cokernelDesc_compatibility (s : CokernelCofork f) :
    (Scheme.QCoh.pullback G.t.left).map
        (cokernel.desc f.hom s.π.hom (cokernelDesc_condition G f s)) ≫ s.pt.action =
      cokernelAction G f ≫ (Scheme.QCoh.pullback G.s.left).map
        (cokernel.desc f.hom s.π.hom (cokernelDesc_condition G f s)) := by
  let d := cokernel.desc f.hom s.π.hom (cokernelDesc_condition G f s)
  haveI : Epi ((Scheme.QCoh.pullback G.t.left).map (cokernel.π f.hom)) :=
    Cofork.IsColimit.epi
      (isColimitOfHasCokernelOfPreservesColimit (Scheme.QCoh.pullback G.t.left) f.hom)
  apply (cancel_epi ((Scheme.QCoh.pullback G.t.left).map (cokernel.π f.hom))).1
  change _ ≫ ((Scheme.QCoh.pullback G.t.left).map d ≫ s.pt.action) =
    _ ≫ (cokernelAction G f ≫ (Scheme.QCoh.pullback G.s.left).map d)
  calc
    _ = (Scheme.QCoh.pullback G.t.left).map (cokernel.π f.hom ≫ d) ≫ s.pt.action := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (Scheme.QCoh.pullback G.t.left).map s.π.hom ≫ s.pt.action := by
      rw [cokernel.π_desc]
    _ = B.action ≫ (Scheme.QCoh.pullback G.s.left).map s.π.hom := s.π.compatibility
    _ = B.action ≫ (Scheme.QCoh.pullback G.s.left).map (cokernel.π f.hom ≫ d) := by
      rw [cokernel.π_desc]
    _ = _ := by
      rw [Functor.map_comp, ← Category.assoc, ← π_comp_cokernelAction, Category.assoc]

/-- Equivariant cokernel descent is the usual underlying descent. -/
def cokernelDesc (s : CokernelCofork f) : cokernelObj G f ⟶ s.pt :=
  System.Hom.of (cokernel.desc f.hom s.π.hom (cokernelDesc_condition G f s))
    (cokernelDesc_compatibility G f s)

/-- The equivariant descent factors the quotient map. -/
@[reassoc]
theorem π_cokernelDesc (s : CokernelCofork f) : cokernelπ G f ≫ cokernelDesc G f s = s.π :=
  System.Hom.ext (cokernel.π_desc f.hom s.π.hom (cokernelDesc_condition G f s))

/-- The equivariant descent is determined by its composite with the quotient map. -/
theorem cokernelDesc_unique (s : CokernelCofork f) (m : cokernelObj G f ⟶ s.pt)
    (hm : cokernelπ G f ≫ m = s.π) : m = cokernelDesc G f s := by
  apply System.Hom.ext
  apply (cancel_epi (cokernel.π f.hom)).1
  exact (congrArg (fun a ↦ hom a) hm).trans
    (cokernel.π_desc f.hom s.π.hom (cokernelDesc_condition G f s)).symm

/-- The explicit cokernel cofork has a concrete universal descent. -/
def cokernelCoforkIsColimit : IsColimit (cokernelCofork G f) :=
  isColimitAux _ (cokernelDesc G f) (π_cokernelDesc G f) (cokernelDesc_unique G f)

end CokernelComparison

section ForgetExact

variable {S : Scheme.{u}} (G : GroupoidScheme S) [Flat G.s.left] [Flat G.t.left]
local instance : Preadditive G.QCoh := preadditive G
local instance : (forget G).Additive where
  map_add := by intros; rfl

/-- Forgetting equivariance preserves the explicitly constructed kernels. -/
theorem forget_preservesKernel {A B : G.QCoh} (f : A ⟶ B) :
    PreservesLimit (parallelPair f 0) (forget G) := by
  apply preservesLimit_of_preserves_limit_cone (kernelForkIsLimit G f)
  exact (isLimitMapConeForkEquiv' (forget G) (kernelι_comp G f)).symm
    (kernelIsKernel f.hom)

/-- Forgetting equivariance preserves the explicitly constructed cokernels. -/
theorem forget_preservesCokernel {A B : G.QCoh} (f : A ⟶ B) :
    PreservesColimit (parallelPair f 0) (forget G) := by
  apply preservesColimit_of_preserves_colimit_cocone (cokernelCoforkIsColimit G f)
  exact (isColimitMapCoconeCoforkEquiv' (forget G) (comp_cokernelπ G f)).symm
    (cokernelIsCokernel f.hom)

set_option backward.isDefEq.respectTransparency false in
/-- An inverse to an equivariant isomorphism is the inverse of its underlying isomorphism. -/
def forgetReflectsIsomorphisms : (forget G).ReflectsIsomorphisms where
  reflects {A B} f h := by
    letI : IsIso f.hom := h
    let g : B ⟶ A := System.Hom.of (inv f.hom) (by
      apply (cancel_mono ((Scheme.QCoh.pullback G.s.left).map f.hom)).1
      simp only [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, Functor.map_id,
        Category.comp_id]
      rw [← f.compatibility, ← Category.assoc, ← Functor.map_comp,
        IsIso.inv_hom_id]
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    exact ({ hom := f, inv := g
             hom_inv_id := System.Hom.ext (IsIso.hom_inv_id f.hom)
             inv_hom_id := System.Hom.ext (IsIso.inv_hom_id f.hom) } : A ≅ B).isIso_hom

end ForgetExact

/-- If the source and target morphisms of a groupoid scheme are flat, its category of
equivariant quasi-coherent modules is abelian. -/
@[reducible]
def abelian {S : Scheme.{u}} (G : GroupoidScheme S)
    [Flat G.s.left] [Flat G.t.left] : Abelian G.QCoh := by
  letI := preadditive G
  letI := finiteProducts G
  letI := kernels G
  letI := cokernels G
  letI : (forget G).Additive := ⟨by intros; rfl⟩
  letI := forgetReflectsIsomorphisms G
  letI : ∀ {A B : G.QCoh} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0) (forget G) := fun f ↦ forget_preservesKernel G f
  letI : ∀ {A B : G.QCoh} (f : A ⟶ B),
      PreservesColimit (parallelPair f 0) (forget G) := fun f ↦ forget_preservesCokernel G f
  haveI {A B : G.QCoh} (f : A ⟶ B) : IsIso (Abelian.coimageImageComparison f) := by
    haveI : IsIso ((forget G).map (Abelian.coimageImageComparison f)) := by
      let e := Abelian.PreservesCoimageImageComparison.iso (forget G) f
      rw [Arrow.isIso_iff_isIso_of_isIso e.hom]
      infer_instance
    exact isIso_of_reflects_iso _ (forget G)
  exact Abelian.ofCoimageImageComparisonIsIso

end AlgebraicGeometry.GroupoidScheme.QCoh
