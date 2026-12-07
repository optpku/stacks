module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal.PreservesColimits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products of module sheaves on a ringed site

This file names the ambient monoidal operations on the category of module sheaves over a
commutative ring sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite (ringSheaf ringedSiteModuleCategory)

noncomputable section

universe u v w z

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace SheafOfModules.RingedSite

/-- The tensor product of two sheaves of modules on a commutative ringed site. -/
@[stacks 03L6 "tensor product of module sheaves"]
noncomputable abbrev moduleTensor {𝒪 : Sheaf J CommRingCat.{w}}
    (ℱ 𝒢 : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  tensorObj ℱ 𝒢

/-- Notation for the tensor product of module sheaves. -/
scoped infixr:70 " ⊗ " => moduleTensor

/-- The tensor morphism induced by a morphism in each factor. -/
@[stacks 03L6 "tensor map of module sheaves"]
noncomputable abbrev moduleTensorMap {𝒪 : Sheaf J CommRingCat.{w}}
    {ℱ₁ ℱ₂ 𝒢₁ 𝒢₂ : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (α : ℱ₁ ⟶ ℱ₂) (β : 𝒢₁ ⟶ 𝒢₂) :
    moduleTensor ℱ₁ 𝒢₁ ⟶ moduleTensor ℱ₂ 𝒢₂ :=
  tensorHom α β

namespace Tensor

/-- The endofunctor given by tensoring module sheaves on the right by a fixed module. -/
@[stacks 03L6 "right tensor functor on module sheaves"]
noncomputable abbrev rightFunctor {𝒪 : Sheaf J CommRingCat.{w}}
    (𝒢 : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 ⥤
      ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  tensorRight 𝒢

/-- The endofunctor given by tensoring module sheaves on the left by a fixed module. -/
@[stacks 03L6 "left tensor functor on module sheaves"]
noncomputable abbrev leftFunctor {𝒪 : Sheaf J CommRingCat.{w}}
    (ℱ : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    ringedSiteModuleCategory.{u, v, w, w} J 𝒪 ⥤
      ringedSiteModuleCategory.{u, v, w, w} J 𝒪 :=
  tensorLeft ℱ

end Tensor




namespace Tensor.CoefficientChange

open Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C₀ : Type u} [Category.{v} C₀] {J₀ : GrothendieckTopology C₀}
variable [J₀.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J₀ CommRingCat.{w})

/-- The pointwise tensor, allowing module sections in a larger universe than the rings.
This uses the original coefficient ring, before any coefficient transport. -/
def presheafTensor
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj) :
    PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj where
  obj U := ModuleCat.of (O.obj.obj U) (TensorProduct (O.obj.obj U) (M.obj U) (N.obj U))
  map {U V} f := ModuleCat.ofHom
    (X := ModuleCat.of (O.obj.obj U) (TensorProduct (O.obj.obj U) (M.obj U) (N.obj U)))
    (Y := (ModuleCat.restrictScalars ((ringSheaf.{u, v, w} J₀ O).obj.map f).hom).obj
      (ModuleCat.of (O.obj.obj V) (TensorProduct (O.obj.obj V) (M.obj V) (N.obj V)))) <|
    TensorProduct.lift <| LinearMap.mk₂ (O.obj.obj U)
    (fun m n ↦ (show M.obj V from M.map f m) ⊗ₜ[O.obj.obj V]
      (show N.obj V from N.map f n))
    (by intros; simp only [map_add, TensorProduct.add_tmul])
    (by intro a m n; dsimp; erw [M.map_smul]; rfl)
    (by intros; simp only [map_add, TensorProduct.tmul_add])
    (by
      intro a m n
      dsimp
      erw [N.map_smul, TensorProduct.tmul_smul (r := O.obj.map f a)]
      rfl)
  map_id U := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext m n
    change (show M.obj U from M.map (𝟙 U) m) ⊗ₜ[O.obj.obj U]
      (show N.obj U from N.map (𝟙 U) n) = m ⊗ₜ[O.obj.obj U] n
    have hm := ConcreteCategory.congr_hom (M.presheaf.map_id U) m
    have hn := ConcreteCategory.congr_hom (N.presheaf.map_id U) n
    exact congrArg₂ (fun m n ↦ m ⊗ₜ[O.obj.obj U] n) hm hn
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext m n
    exact congrArg₂ (fun m n ↦ m ⊗ₜ[O.obj.obj _] n)
      (M.map_comp_apply f g m) (N.map_comp_apply f g n)

/-- The pointwise tensor acts on morphisms by the usual tensor of linear maps. -/
def presheafTensorMap
    {M M' N N' : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj}
    (f : M ⟶ M') (g : N ⟶ N') :
    presheafTensor O M N ⟶ presheafTensor O M' N' where
  app U := ModuleCat.ofHom (TensorProduct.map (f.app U).hom (g.app U).hom)
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n =>
      exact congrArg₂ (fun (m : M'.obj V) (n : N'.obj V) ↦ m ⊗ₜ[O.obj.obj V] n)
        (PresheafOfModules.naturality_apply f i m)
        (PresheafOfModules.naturality_apply g i n)
    | add a b ha hb => simp only [map_add, ha, hb]

variable [J₀.HasSheafCompose (forget₂ CommRingCat.{max w z} RingCat.{max w z})]


/-- A module with `ULift` coefficients acting through `ULift.down`. -/
abbrev liftModule {R : Type w} [CommRing R] (M : ModuleCat.{max w z} R) :
    ModuleCat.{max w z} (ULift.{z} R) :=
  (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} R ≃+* R).toRingHom).obj M

/-- The explicit forward tensor comparison for modules over a single ring. -/
def tensorHomApp {R : Type w} [CommRing R] (M N : ModuleCat.{max w z} R) :
    liftModule (ModuleCat.of R (TensorProduct R M N)) ⟶
      ModuleCat.of (ULift.{z} R)
        (TensorProduct (ULift.{z} R) (liftModule M) (liftModule N)) := by
  let T := ModuleCat.of (ULift.{z} R)
    (TensorProduct (ULift.{z} R) (liftModule M) (liftModule N))
  let T' := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} R ≃+* R).symm.toRingHom).obj T
  let f : TensorProduct R M N →ₗ[R] T' :=
    TensorProduct.lift <| LinearMap.mk₂ R
      (fun m n ↦ m ⊗ₜ[ULift.{z} R] n)
      (by intros; exact TensorProduct.add_tmul _ _ _)
      (by
        intro r m n
        exact (TensorProduct.smul_tmul' (R := ULift.{z} R) (ULift.up r) m n).symm)
      (by intros; exact TensorProduct.tmul_add _ _ _)
      (by
        intro r m n
        exact TensorProduct.tmul_smul (R := ULift.{z} R) (ULift.up r) m n)
  exact ModuleCat.ofHom
    (X := liftModule (ModuleCat.of R (TensorProduct R M N))) (Y := T)
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r t ↦ f.map_smul r.down t }

/-- The explicit reverse tensor comparison for modules over a single ring. -/
def tensorInvApp {R : Type w} [CommRing R] (M N : ModuleCat.{max w z} R) :
    ModuleCat.of (ULift.{z} R)
        (TensorProduct (ULift.{z} R) (liftModule M) (liftModule N)) ⟶
      liftModule (ModuleCat.of R (TensorProduct R M N)) :=
  ModuleCat.ofHom
    (X := ModuleCat.of (ULift.{z} R)
      (TensorProduct (ULift.{z} R) (liftModule M) (liftModule N)))
    (Y := liftModule (ModuleCat.of R (TensorProduct R M N))) <|
      TensorProduct.lift <| LinearMap.mk₂ (ULift.{z} R)
        (fun m n ↦ m ⊗ₜ[R] n)
        (by intros; exact TensorProduct.add_tmul _ _ _)
        (by intros; exact (TensorProduct.smul_tmul' _ _ _).symm)
        (by intros; exact TensorProduct.tmul_add _ _ _)
        (by intros; exact TensorProduct.tmul_smul _ _ _)

/-- The comparison changes the balancing ring using `ULift.down`; it fixes pure tensors. -/
def presheafTensorHom
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj) :
    (CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj
        (presheafTensor O M N) ⟶
      presheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj M)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj N) where
  app U := tensorHomApp (R := O.obj.obj U) (M.obj U) (N.obj U)
  naturality i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n => rfl
    | add a b ha hb => simp only [map_add, ha, hb]

/-- The reverse comparison changes balancing using `ULift.up`; it too fixes pure tensors. -/
def presheafTensorInv
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj) :
    presheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj M)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj N) ⟶
      (CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj
        (presheafTensor O M N) where
  app U := tensorInvApp (R := O.obj.obj U) (M.obj U) (N.obj U)
  naturality i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n => rfl
    | add a b ha hb => simp only [map_add, ha, hb]

/-- Both maps of the coefficient tensor comparison are explicitly defined above. -/
def presheafTensorIso
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj) :
    (CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj
        (presheafTensor O M N) ≅
      presheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj M)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj N) where
  hom := presheafTensorHom O M N
  inv := presheafTensorInv O M N
  hom_inv_id := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  inv_hom_id := by
    ext U : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n => rfl
    | add a b ha hb => simp only [map_add, ha, hb]

@[simp] theorem presheafTensorIso_hom_tmul
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj)
    (U : C₀ᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (presheafTensorIso O M N).hom.app U (m ⊗ₜ[O.obj.obj U] n) =
      m ⊗ₜ[ULift.{z} (O.obj.obj U)] n := rfl

@[simp] theorem presheafTensorIso_inv_tmul
    (M N : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj)
    (U : C₀ᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (presheafTensorIso O M N).inv.app U (m ⊗ₜ[ULift.{z} (O.obj.obj U)] n) =
      m ⊗ₜ[O.obj.obj U] n := rfl

/-- In particular the comparison commutes with the two maps used in tensor differentials. -/
theorem presheafTensorIso_naturality
    {M M' N N' : PresheafOfModules.{max w z} (ringSheaf.{u, v, w} J₀ O).obj}
    (f : M ⟶ M') (g : N ⟶ N') :
    (CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).map
        (presheafTensorMap O f g) ≫ (presheafTensorIso O M' N').hom =
      (presheafTensorIso O M N).hom ≫
        presheafTensorMap.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
          ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).map f)
          ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).map g) := by
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

section Sheaves

variable [HasWeakSheafify J₀ AddCommGrpCat.{max w z}]
variable [J₀.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The canonical tensor over the original ring: sheafify its pointwise tensor.
No transported tensor or arbitrary monoidal structure enters this definition. -/
def sheafTensor
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) :
    ringedSiteModuleCategory.{u, v, max w z, w} J₀ O :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).obj
    (presheafTensor O M.val N.val)


/-- At the original coefficient universe, this pointwise definition is the existing
canonical tensor from monoidal localization. -/
def canonicalTensorIso
    [HasWeakSheafify J₀ AddCommGrpCat.{w}]
    [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M N : ringedSiteModuleCategory.{u, v, w, w} J₀ O) :
    moduleTensor (𝒪 := O) M N ≅ sheafTensor.{u, v, w, 0} O M N :=
  tensorIso
      (asIso ((PresheafOfModules.sheafificationAdjunction.{w}
        (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).counit.app M)).symm
      (asIso ((PresheafOfModules.sheafificationAdjunction.{w}
        (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).counit.app N)).symm ≪≫
    Functor.Monoidal.μIso
      (PresheafOfModules.sheafification.{w} (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)) M.val N.val

/-- Morphisms of the canonical, sheafified pointwise tensor. -/
def sheafTensorMap
    {M M' N N' : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O}
    (f : M ⟶ M') (g : N ⟶ N') : sheafTensor O M N ⟶ sheafTensor O M' N' :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).map
    (presheafTensorMap O f.val g.val)

/-- The tensor comparison for sheaves is the explicit pointwise comparison followed by
sheafification, with coefficient/sheafification interchange supplied by its universal property. -/
def sheafTensorIso
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) :
    (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj
        (sheafTensor O M N) ≅
      sheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj M)
        ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj N) :=
  (CoefficientLift.sheafificationIso.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).app
      (presheafTensor O M.val N.val) ≪≫
    (PresheafOfModules.sheafification
      (𝟙 (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj)).mapIso
        (presheafTensorIso O M.val N.val)


/-- Comparison with the actual canonical monoidal tensor over the lifted coefficients. -/
def canonicalTensorComparison
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) :
    (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj
        (sheafTensor O M N) ≅
      moduleTensor (𝒪 := CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj M)
        ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj N) :=
  sheafTensorIso O M N ≪≫
    (canonicalTensorIso (CoefficientLift.commRing.{u, v, w, z} O) _ _).symm


/-- Lower the canonical lifted tensor back to the original coefficients. This is useful
when transporting a replacement complex and its augmentation back to the original ring. -/
def lowerCanonicalTensorIso
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) :
    (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).inverse.obj
        (moduleTensor (𝒪 := CoefficientLift.commRing.{u, v, w, z} O)
          ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj M)
          ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.obj N)) ≅
      sheafTensor O M N :=
  (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).inverse.mapIso
      (canonicalTensorComparison O M N).symm ≪≫
    ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).unitIso.app
      (sheafTensor O M N)).symm


/-- A named monoidal structure for larger module carriers. Its tensor is compared below
with the independently defined, sheafified pointwise tensor over the original coefficients.
It is kept as explicit data to avoid competing with the existing same-universe instance. -/
@[reducible] def monoidalCategory :
    MonoidalCategory (ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) := by
  letI : MonoidalCategory
      (SheafOfModules.{max w z}
        (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O))) :=
    moduleMonoidalCategory (CoefficientLift.commRing.{u, v, w, z} O)
  exact Monoidal.transport
    (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).symm

/-- The transported monoidal tensor really is the original coefficient tensor, by the
explicit comparison of pure tensors and sheafification constructed above. -/
def monoidalTensorIso
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) :
    letI := monoidalCategory O
    tensorObj M N ≅ sheafTensor O M N :=
  lowerCanonicalTensorIso O M N

/-- On sheafification representatives, the sheaf tensor comparison fixes pure tensors. -/
theorem sheafTensorIso_hom_tmul
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O)
    (U : C₀ᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorIso O M N).hom.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).unit.app
            (presheafTensor O M.val N.val)).app U (m ⊗ₜ[O.obj.obj U] n)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj)).unit.app
          (presheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
            ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj M.val)
            ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj N.val))).app U
              (m ⊗ₜ[ULift.{z} (O.obj.obj U)] n) := by
  change ((PresheafOfModules.sheafification _).map
      (presheafTensorIso O M.val N.val).hom).val.app U
    (((CoefficientLift.sheafificationIso.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).hom.app
      (presheafTensor O M.val N.val)).val.app U _) = _
  rw [CoefficientLift.sheafificationIso_hom_unit]
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj)).unit.naturality
      (presheafTensorIso O M.val N.val).hom
  exact (congrArg (fun f ↦ f.app U (m ⊗ₜ[O.obj.obj U] n)) h).symm



/-- Naturality for both tensor factors includes the horizontal and vertical differentials
of tensor bicomplexes, without an assumption that the coefficient equivalence is monoidal. -/
theorem sheafTensorIso_naturality
    {M M' N N' : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O}
    (f : M ⟶ M') (g : N ⟶ N') :
    (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.map
        (sheafTensorMap O f g) ≫ (sheafTensorIso O M' N').hom =
      (sheafTensorIso O M N).hom ≫
        sheafTensorMap.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
          ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.map f)
          ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.map g) := by
  let a := PresheafOfModules.sheafification.{max w z} (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)
  let b := PresheafOfModules.sheafification.{max w z}
    (𝟙 (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj)
  let E := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor
  let α := CoefficientLift.sheafificationIso.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)
  change (a ⋙ E).map (presheafTensorMap O f.val g.val) ≫
      (α.hom.app _ ≫ b.map (presheafTensorIso O M'.val N'.val).hom) =
    (α.hom.app _ ≫ b.map (presheafTensorIso O M.val N.val).hom) ≫
      b.map (presheafTensorMap.{u, v, max w z, 0}
        (CoefficientLift.commRing.{u, v, w, z} O)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).map f.val)
        ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).map g.val))
  rw [← Category.assoc, α.hom.naturality]
  change (α.hom.app _ ≫ b.map _) ≫ b.map _ = _
  rw [Category.assoc, ← b.map_comp]
  dsimp only [CoefficientLift.presheafEquivalence]
  erw [presheafTensorIso_naturality]
  rw [b.map_comp]
  exact (Category.assoc _ _ _).symm

/-- The inverse also fixes sheafification representatives of pure tensors. -/
theorem sheafTensorIso_inv_tmul
    (M N : ringedSiteModuleCategory.{u, v, max w z, w} J₀ O)
    (U : C₀ᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafTensorIso O M N).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (CoefficientLift.ring.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj)).unit.app
            (presheafTensor.{u, v, max w z, 0} (CoefficientLift.commRing.{u, v, w, z} O)
              ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj M.val)
              ((CoefficientLift.presheafFunctor.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).obj N.val))).app U
                (m ⊗ₜ[ULift.{z} (O.obj.obj U)] n)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf.{u, v, w} J₀ O).obj)).unit.app
          (presheafTensor O M.val N.val)).app U (m ⊗ₜ[O.obj.obj U] n) := by
  have h := congrArg ((sheafTensorIso O M N).inv.val.app U)
    (sheafTensorIso_hom_tmul O M N U m n)
  exact h.symm.trans (ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.val.app U) (sheafTensorIso O M N).hom_inv_id) _)

end Sheaves


section Total

open CategoryTheory.Limits

variable {I₁ I₂ I₁₂ : Type*}
variable {s₁ : ComplexShape I₁} {s₂ : ComplexShape I₂} (s : ComplexShape I₁₂)
variable [TotalComplexShape s₁ s₂ s] [DecidableEq I₁₂]

/-- The specified coefficient-change comparison is invertible degreewise because
its components are the canonical comparisons for preserved coproducts. -/
theorem totalComparison_isIso
    (K : HomologicalComplex₂ (ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) s₁ s₂)
    [K.HasTotal s]
    [(((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.mapHomologicalComplex₂
      s₁ s₂).obj K).HasTotal s] :
    IsIso (HomologicalComplex₂.Total.Map.Comparison.hom
      (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor K s) := by
  let F := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor
  letI (n : I₁₂) : IsIso ((HomologicalComplex₂.Total.Map.Comparison.hom F K s).f n) := by
    letI : HasCoproduct (fun b ↦ F.obj (K.toGradedObject.mapObjFun (ComplexShape.π s₁ s₂ s) n b)) :=
      (inferInstance : HasCoproduct
        (((F.mapHomologicalComplex₂ s₁ s₂).obj K).toGradedObject.mapObjFun (ComplexShape.π s₁ s₂ s) n))
    change IsIso (sigmaComparison F
      (K.toGradedObject.mapObjFun (ComplexShape.π s₁ s₂ s) n))
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Coefficient change commutes with totalization, including unbounded coproduct totals.
The forward arrow is the specified coproduct comparison. Its unique inverse uses the
existing named preservation theorem, rather than choosing a total complex or an isomorphism. -/
def totalIso
    (K : HomologicalComplex₂ (ringedSiteModuleCategory.{u, v, max w z, w} J₀ O) s₁ s₂)
    [K.HasTotal s]
    [(((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.mapHomologicalComplex₂
      s₁ s₂).obj K).HasTotal s] :
    (((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.mapHomologicalComplex₂
      s₁ s₂).obj K).total s ≅
      ((CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor.mapHomologicalComplex
        s).obj (K.total s) := by
  let F := (CoefficientLift.equivalence.{u, v, w, z} (ringSheaf.{u, v, w} J₀ O)).functor
  letI : IsIso (HomologicalComplex₂.Total.Map.Comparison.hom F K s) :=
    totalComparison_isIso O s K
  exact asIso (HomologicalComplex₂.Total.Map.Comparison.hom F K s)

end Total

end Tensor.CoefficientChange

end SheafOfModules.RingedSite
