module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Noncommutative.Modules
public import ReasLib.Algebra.Module.Bimodule.RelativeTensor
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-! # Relative tensor of a right and a left module sheaf

The tensor is the additive sheafification of the objectwise balancing quotient.
The quotient owner is `Module.Bimodule.RelativeTensor`, specialized to the ground ring ℤ.
Only the additive group is retained: a general ring does not act on this tensor.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory
open SheafOfModules.RingedSite.Noncommutative

universe u v w z
namespace SheafOfModules.RingedSite.Tensor.Relative

section Algebra
variable (A : Type w) [Ring A]
variable (M N : Type z) [AddCommGroup M] [AddCommGroup N]
variable [Module Aᵐᵒᵖ M] [Module A N]

/-- The actual balanced quotient of the integral tensor product. -/
abbrev Product := Module.Bimodule.RelativeTensor.Product (R := ℤ) (A := A) (M := M) (N := N)
/-- The canonical quotient map. -/
abbrev mk := Module.Bimodule.RelativeTensor.mk (R := ℤ) (A := A) (M := M) (N := N)
/-- The class of a pure tensor. -/
abbrev tmul := Module.Bimodule.RelativeTensor.tmul (R := ℤ) (A := A) (M := M) (N := N)

variable {A M N}
@[simp] theorem balance (a : A) (m : M) (n : N) :
    tmul A M N (MulOpposite.op a • m) n = tmul A M N m (a • n) :=
  Module.Bimodule.RelativeTensor.tmul_balance m a n

/-- The explicit universal map from the balancing quotient. -/
abbrev lift {Q : Type z} [AddCommGroup Q] (b : M →ₗ[ℤ] N →ₗ[ℤ] Q)
    (hb : ∀ (a : A) (m : M) (n : N), b (MulOpposite.op a • m) n = b m (a • n)) :=
  Module.Bimodule.RelativeTensor.lift (R := ℤ) (A := A) b hb

@[simp] theorem lift_tmul {Q : Type z} [AddCommGroup Q]
    (b : M →ₗ[ℤ] N →ₗ[ℤ] Q)
    (hb : ∀ (a : A) (m : M) (n : N), b (MulOpposite.op a • m) n = b m (a • n)) (m : M) (n : N) :
    lift b hb (tmul A M N m n) = b m n :=
  Module.Bimodule.RelativeTensor.lift_tmul b hb m n

/-- Maps out of the quotient are determined by their pure tensor values. -/
theorem hom_ext {Q : Type z} [AddCommGroup Q]
    {f g : Product A M N →+ Q}
    (h : ∀ m n, f (tmul A M N m n) = g (tmul A M N m n)) : f = g := by
  ext x
  induction x using Module.Bimodule.RelativeTensor.induction_on with
  | zero => simp
  | tmul m n => exact h m n
  | add x y hx hy => simp only [map_add, hx, hy]

variable {B : Type w} [Ring B]
variable {M' N' : Type z} [AddCommGroup M'] [AddCommGroup N']
variable [Module Bᵐᵒᵖ M'] [Module B N']

/-- The bilinear pairing used for both restrictions and maps of factors. -/
def mapPair (f : M →+ M') (g : N →+ N') : M →ₗ[ℤ] N →ₗ[ℤ] Product B M' N' :=
  LinearMap.mk₂ ℤ (fun m n => tmul B M' N' (f m) (g n))
    (by intros; simp [tmul, Module.Bimodule.RelativeTensor.tmul, TensorProduct.add_tmul])
    (by
      intro r m n
      rw [map_zsmul]
      exact
        (Module.Bimodule.RelativeTensor.tmulLeft (R := ℤ) (A := B) (M := M') (g n)).map_smul r (f m))
    (by intros; simp [tmul, Module.Bimodule.RelativeTensor.tmul, TensorProduct.tmul_add])
    (by
      intro r m n
      rw [map_zsmul]
      exact
        (Module.Bimodule.RelativeTensor.tmulRight (R := ℤ) (A := B) (N := N') (f m)).map_smul r (g n))

/-- A pair of semilinear additive maps preserves balancing. -/
theorem mapPair_balanced (φ : A →+* B) (f : M →+ M') (g : N →+ N')
    (hf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (φ a) • f m)
    (hg : ∀ (a : A) (n : N), g (a • n) = φ a • g n) :
    ∀ (a : A) (m : M) (n : N), mapPair (B := B) f g (MulOpposite.op a • m) n = mapPair (B := B) f g m (a • n) := by
  intro a m n
  change tmul B M' N' (f _) (g _) = tmul B M' N' (f _) (g _)
  rw [hf, hg, balance]

/-- The induced map, also allowing a change of coefficient ring. -/
def map (φ : A →+* B) (f : M →+ M') (g : N →+ N')
    (hf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (φ a) • f m)
    (hg : ∀ (a : A) (n : N), g (a • n) = φ a • g n) : Product A M N →+ Product B M' N' :=
  (lift (mapPair (B := B) f g) (mapPair_balanced φ f g hf hg)).toAddMonoidHom

@[simp] theorem map_tmul (φ : A →+* B) (f : M →+ M') (g : N →+ N')
    (hf : ∀ (a : A) (m : M), f (MulOpposite.op a • m) = MulOpposite.op (φ a) • f m)
    (hg : ∀ (a : A) (n : N), g (a • n) = φ a • g n) (m : M) (n : N) :
    map φ f g hf hg (tmul A M N m n) = tmul B M' N' (f m) (g n) := rfl
end Algebra

section Presheaves
variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})
variable (M : RightPresheaf.{u, v, w, z} R) (N : PresheafOfModules.{z} R)

/-- Restriction is induced by restriction in each factor and the ring restriction. -/
def restrict {U V : Cᵒᵖ} (i : U ⟶ V) :
    Product (R.obj U) (M.obj U) (N.obj U) →+
      Product (R.obj V) (M.obj V) (N.obj V) :=
  map (R.map i).hom (M.map i).hom.toAddMonoidHom (N.map i).hom.toAddMonoidHom
    (fun a m => M.map_smul i (MulOpposite.op a) m)
    (fun a n => N.map_smul i a n)

@[simp] theorem restrict_tmul {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    restrict R M N i (tmul (R.obj U) (M.obj U) (N.obj U) m n) =
      tmul (R.obj V) (M.obj V) (N.obj V) (M.map i m) (N.map i n) := rfl

theorem restrict_id (U : Cᵒᵖ) : restrict R M N (𝟙 U) = AddMonoidHom.id _ := by
  apply hom_ext
  intro m n
  simp only [restrict_tmul, AddMonoidHom.id_apply]
  exact congrArg₂ (tmul (R.obj U) (M.obj U) (N.obj U))
    (ConcreteCategory.congr_hom (M.presheaf.map_id U) m)
    (ConcreteCategory.congr_hom (N.presheaf.map_id U) n)

theorem restrict_comp {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    restrict R M N (i ≫ j) = (restrict R M N j).comp (restrict R M N i) := by
  apply hom_ext
  intro m n
  simp only [restrict_tmul, AddMonoidHom.comp_apply]
  rw [M.map_comp_apply, N.map_comp_apply]

/-- The objectwise balancing quotient as an additive presheaf. -/
def presheaf : Cᵒᵖ ⥤ AddCommGrpCat.{z} where
  obj U := AddCommGrpCat.of (Product (R.obj U) (M.obj U) (N.obj U))
  map i := AddCommGrpCat.ofHom (restrict R M N i)
  map_id U := congrArg AddCommGrpCat.ofHom (restrict_id R M N U)
  map_comp i j := congrArg AddCommGrpCat.ofHom (restrict_comp R M N i j)

variable {M N} {M' : RightPresheaf.{u, v, w, z} R} {N' : PresheafOfModules.{z} R}
/-- Objectwise simultaneous map of both factors. -/
def mapApp (f : M ⟶ M') (g : N ⟶ N') (U : Cᵒᵖ) :
    Product (R.obj U) (M.obj U) (N.obj U) →+ Product (R.obj U) (M'.obj U) (N'.obj U) :=
  map (RingHom.id _) (f.app U).hom.toAddMonoidHom (g.app U).hom.toAddMonoidHom
    (fun a m => (f.app U).hom.map_smul (MulOpposite.op a) m)
    (fun a n => (g.app U).hom.map_smul a n)

/-- The two-factor map commutes with restriction. -/
theorem mapApp_naturality (f : M ⟶ M') (g : N ⟶ N') {U V : Cᵒᵖ} (i : U ⟶ V) :
    (mapApp R f g V).comp (restrict R M N i) =
      (restrict R M' N' i).comp (mapApp R f g U) := by
  apply hom_ext
  intro m n
  change tmul (R.obj V) (M'.obj V) (N'.obj V)
    (f.app V (M.map i m)) (g.app V (N.map i n)) =
    tmul (R.obj V) (M'.obj V) (N'.obj V)
      (M'.map i (f.app U m)) (N'.map i (g.app U n))
  rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]

/-- The tensor presheaf map in both variables. -/
def presheafMap (f : M ⟶ M') (g : N ⟶ N') : presheaf R M N ⟶ presheaf R M' N' where
  app U := AddCommGrpCat.ofHom (mapApp R f g U)
  naturality {U V} i := congrArg AddCommGrpCat.ofHom (mapApp_naturality R f g i)

@[simp] theorem presheafMap_tmul (f : M ⟶ M') (g : N ⟶ N') (U : Cᵒᵖ)
    (m : M.obj U) (n : N.obj U) :
    (presheafMap R f g).app U (tmul (R.obj U) (M.obj U) (N.obj U) m n) =
      tmul (R.obj U) (M'.obj U) (N'.obj U) (f.app U m) (g.app U n) := rfl

@[simp] theorem presheafMap_id : presheafMap R (𝟙 M) (𝟙 N) = 𝟙 (presheaf R M N) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intros
  rfl

theorem presheafMap_comp {M'' : RightPresheaf.{u, v, w, z} R}
    {N'' : PresheafOfModules.{z} R} (f : M ⟶ M') (g : N ⟶ N')
    (f' : M' ⟶ M'') (g' : N' ⟶ N'') :
    presheafMap R (f ≫ f') (g ≫ g') = presheafMap R f g ≫ presheafMap R f' g' := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intros
  rfl

/-- Natural balanced biadditive pairings with values in an additive presheaf.
The properties describe the input pairing, not an assumed tensor object. -/
structure Pairing (M : RightPresheaf.{u, v, w, z} R) (N : PresheafOfModules.{z} R)
    (Q : Cᵒᵖ ⥤ AddCommGrpCat.{z}) where
  app (U : Cᵒᵖ) : M.obj U →ₗ[ℤ] N.obj U →ₗ[ℤ] Q.obj U
  balanced (U : Cᵒᵖ) (a : R.obj U) (m : M.obj U) (n : N.obj U) :
    app U (MulOpposite.op a • m) n = app U m (a • n)
  naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    Q.map i (app U m n) = app V (M.map i m) (N.map i n)

variable {Q : Cᵒᵖ ⥤ AddCommGrpCat.{z}}
/-- Naturality of the explicit quotient descent. -/
theorem pairingLift_naturality (b : Pairing R M N Q) {U V : Cᵒᵖ} (i : U ⟶ V) :
    ((lift (b.app V) (b.balanced V)).toAddMonoidHom).comp (restrict R M N i) =
      (Q.map i).hom.comp (lift (b.app U) (b.balanced U)).toAddMonoidHom := by
  apply hom_ext
  intro m n
  change lift (b.app V) (b.balanced V) (restrict R M N i (tmul _ _ _ m n)) =
    Q.map i (lift (b.app U) (b.balanced U) (tmul _ _ _ m n))
  rw [restrict_tmul, lift_tmul, lift_tmul]
  exact (b.naturality i m n).symm

/-- A natural balanced pairing descends objectwise through the actual quotient. -/
def pairingLift (b : Pairing R M N Q) : presheaf R M N ⟶ Q where
  app U := AddCommGrpCat.ofHom (lift (b.app U) (b.balanced U)).toAddMonoidHom
  naturality {U V} i := congrArg AddCommGrpCat.ofHom (pairingLift_naturality R b i)

@[simp] theorem pairingLift_tmul (b : Pairing R M N Q) (U : Cᵒᵖ)
    (m : M.obj U) (n : N.obj U) :
    (pairingLift R b).app U (tmul (R.obj U) (M.obj U) (N.obj U) m n) = b.app U m n :=
  lift_tmul (A := R.obj U) (b.app U) (b.balanced U) m n

/-- The objectwise universal map is unique as a presheaf map. -/
theorem pairingLift_unique (b : Pairing R M N Q) (f : presheaf R M N ⟶ Q)
    (hf : ∀ U m n, f.app U (tmul (R.obj U) (M.obj U) (N.obj U) m n) = b.app U m n) :
    f = pairingLift R b := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro m n
  exact (hf U m n).trans (pairingLift_tmul R b U m n).symm
end Presheaves

section Sheaves
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{z}]

/-- Relative tensor is additive sheafification, with neither a chosen object nor an inverse. -/
def sheaf (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R) :
    Sheaf J AddCommGrpCat.{z} :=
  (presheafToSheaf J AddCommGrpCat.{z}).obj (presheaf R.obj M.val N.val)

/-- Actual bifunctor on the product of the canonical module categories. -/
def bifunctor : RightModule.{u, v, w, z} R × LeftModule.{u, v, w, z} R ⥤
    Sheaf J AddCommGrpCat.{z} where
  obj X := sheaf R X.1 X.2
  map f := (presheafToSheaf J AddCommGrpCat.{z}).map (presheafMap R.obj f.1.val f.2.val)
  map_id X := by
    change (presheafToSheaf J AddCommGrpCat).map (presheafMap R.obj (𝟙 X.1.val) (𝟙 X.2.val)) = _
    rw [presheafMap_id]
    exact (presheafToSheaf J AddCommGrpCat).map_id _
  map_comp f g := by
    change (presheafToSheaf J AddCommGrpCat).map (presheafMap R.obj (f.1.val ≫ g.1.val) (f.2.val ≫ g.2.val)) = _
    rw [presheafMap_comp]
    exact (presheafToSheaf J AddCommGrpCat).map_comp _ _

/-- Pure tensors in the associated sheaf are images under the sheafification unit. -/
def sheafTmul (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) : (sheaf R M N).obj.obj U :=
  ((sheafificationAdjunction J AddCommGrpCat.{z}).unit.app
    (presheaf R.obj M.val N.val)).app U (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n)

/-- Restriction of a pure tensor in the tensor sheaf. -/
theorem sheafTmul_restrict (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U) :
    (sheaf R M N).obj.map i (sheafTmul R M N U m n) =
      sheafTmul R M N V (M.val.map i m) (N.val.map i n) := by
  let η := (sheafificationAdjunction J AddCommGrpCat.{z}).unit.app
    (presheaf R.obj M.val N.val)
  exact (ConcreteCategory.congr_hom (η.naturality i)
    (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n)).symm

/-- Both factor maps act on the sheafification representatives by their usual formula. -/
theorem sheafTmul_map {M M' : RightModule.{u, v, w, z} R}
    {N N' : LeftModule.{u, v, w, z} R} (f : M ⟶ M') (g : N ⟶ N')
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    ((bifunctor R).map (X := (M, N)) (Y := (M', N')) (f, g)).hom.app U (sheafTmul R M N U m n) =
      sheafTmul R M' N' U (f.val.app U m) (g.val.app U n) := by
  have h := (sheafificationAdjunction J AddCommGrpCat.{z}).unit.naturality
    (presheafMap R.obj f.val g.val)
  exact (ConcreteCategory.congr_hom (congr_app h U)
    (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n)).symm

/-- The sheafification adjunction gives the universal interface for the explicit quotient.
Combined with `lift` and `hom_ext`, this classifies natural balanced biadditive pairings. -/
def homEquiv (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)
    (Q : Sheaf J AddCommGrpCat.{z}) :
    (sheaf R M N ⟶ Q) ≃ (presheaf R.obj M.val N.val ⟶ Q.obj) :=
  (sheafificationAdjunction J AddCommGrpCat.{z}).homEquiv _ Q

/-- Descent of a natural balanced pairing to the tensor sheaf. -/
def sheafLift (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)
    (Q : Sheaf J AddCommGrpCat.{z}) (b : Pairing R.obj M.val N.val Q.obj) :
    sheaf R M N ⟶ Q :=
  (homEquiv R M N Q).symm (pairingLift R.obj b)

/-- Universal characterization, including uniqueness, without selecting a morphism. -/
theorem sheafLift_unique (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)
    (Q : Sheaf J AddCommGrpCat.{z}) (b : Pairing R.obj M.val N.val Q.obj)
    (f : sheaf R M N ⟶ Q)
    (hf : ∀ U m n, ((homEquiv R M N Q) f).app U
      (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n) = b.app U m n) :
    f = sheafLift R M N Q b := by
  apply (homEquiv R M N Q).injective
  rw [sheafLift, Equiv.apply_symm_apply]
  exact pairingLift_unique R.obj b _ hf
end Sheaves

/-! Local descent of a biadditive pairing. Only the first factor is changed;
the second factor need not be a sheaf. -/
namespace LocalExtension
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {P P' T : Cᵒᵖ ⥤ AddCommGrpCat.{z}} (f : P ⟶ P')
variable [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f]
variable (Q : Sheaf J AddCommGrpCat.{z})
variable (b : ∀ U, P.obj U →ₗ[ℤ] T.obj U →ₗ[ℤ] Q.obj.obj U)
variable (hn : ∀ {U V} (i : U ⟶ V) m n,
  Q.obj.map i (b U m n) = b V (P.map i m) (T.map i n))

include hn in
/-- Local injectivity makes the pairing independent of a local representative. -/
theorem fiber_eq {U : Cᵒᵖ} (m m' : P.obj U) (n : T.obj U)
    (h : f.app U m = f.app U m') : b U m n = b U m' n := by
  apply Q.isSeparated _ _ (Presheaf.equalizerSieve_mem J f m m' h)
  intro V i hi
  rw [hn, hn, hi]

/-- The local values to be glued, on the actual image sieve of the first section. -/
def family (U : Cᵒᵖ) (m : P'.obj U) (n : T.obj U) :
    Presieve.FamilyOfElements (Q.obj ⋙ CategoryTheory.forget _) (Presheaf.imageSieve f m).arrows :=
  fun V i hi => b (Opposite.op V) (Presheaf.localPreimage f m i hi) (T.map i.op n)

include hn in
/-- Local representatives agree after restriction, by separatedness and local injectivity. -/
theorem family_compatible (U : Cᵒᵖ) (m : P'.obj U) (n : T.obj U) :
    (family f Q b U m n).Compatible := by
  rw [Presieve.compatible_iff_sieveCompatible]
  intro V W i j hi
  dsimp [family]
  rw [hn]
  simp only [op_comp, T.map_comp, ConcreteCategory.comp_apply]
  apply fiber_eq f Q b hn
  rw [NatTrans.naturality_apply, Presheaf.app_localPreimage,
    Presheaf.app_localPreimage, op_comp, P'.map_comp,
    ConcreteCategory.comp_apply]

/-- Extension by the unique amalgamation of the local pairing values. -/
def desc (U : Cᵒᵖ) (m : P'.obj U) (n : T.obj U) : Q.obj.obj U :=
  (((sheafCompose J (CategoryTheory.forget _)).obj Q).property.isSheafFor _
    (Presheaf.imageSieve_mem J f m)).amalgamate
      (family f Q b U m n) (family_compatible f Q b hn U m n)

/-- The extension has the prescribed value after every restriction with a local lift. -/
theorem desc_spec {U V : Cᵒᵖ} (i : U ⟶ V) (m : P'.obj U) (n : T.obj U)
    (x : P.obj V) (hx : f.app V x = P'.map i m) :
    Q.obj.map i (desc f Q b hn U m n) = b V x (T.map i n) := by
  have h := (((sheafCompose J (CategoryTheory.forget _)).obj Q).property.isSheafFor _
    (Presheaf.imageSieve_mem J f m)).valid_glue
      (family_compatible f Q b hn U m n) i.unop ⟨x, hx⟩
  exact h.trans (fiber_eq f Q b hn _ _ _
    ((Presheaf.app_localPreimage f m i.unop ⟨x, hx⟩).trans hx.symm))

/-- Restriction commutes with gluing the local values. -/
theorem desc_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : P'.obj U) (n : T.obj U) :
    Q.obj.map i (desc f Q b hn U m n) =
      desc f Q b hn V (P'.map i m) (T.map i n) := by
  apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J f (P'.map i m))
  rintro W j ⟨x, hx⟩
  change Q.obj.map j.op (Q.obj.map i _) = Q.obj.map j.op _
  rw [← ConcreteCategory.comp_apply, ← Q.obj.map_comp]
  rw [desc_spec f Q b hn (i ≫ j.op) m n x (by
    simpa only [P'.map_comp, ConcreteCategory.comp_apply] using hx),
    desc_spec f Q b hn j.op (P'.map i m) (T.map i n) x hx]
  simp only [T.map_comp, ConcreteCategory.comp_apply]

@[simp] theorem desc_image (U : Cᵒᵖ) (m : P.obj U) (n : T.obj U) :
    desc f Q b hn U (f.app U m) n = b U m n := by
  simpa using desc_spec f Q b hn (𝟙 U) (f.app U m) n m (by simp)

/-- Additivity in the first variable is checked on the intersection of two image sieves. -/
theorem desc_add_left (U : Cᵒᵖ) (m m' : P'.obj U) (n : T.obj U) :
    desc f Q b hn U (m + m') n = desc f Q b hn U m n + desc f Q b hn U m' n := by
  apply Q.isSeparated _ _ (J.intersection_covering
    (Presheaf.imageSieve_mem J f m) (Presheaf.imageSieve_mem J f m'))
  rintro V i ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  rw [map_add, desc_spec f Q b hn i.op m n x hx,
    desc_spec f Q b hn i.op m' n y hy,
    desc_spec f Q b hn i.op (m + m') n (x + y) (by rw [map_add, hx, hy, map_add])]
  simp

/-- Additivity in the second variable uses a single image sieve. -/
theorem desc_add_right (U : Cᵒᵖ) (m : P'.obj U) (n n' : T.obj U) :
    desc f Q b hn U m (n + n') = desc f Q b hn U m n + desc f Q b hn U m n' := by
  apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J f m)
  rintro V i ⟨x, hx⟩
  rw [map_add, desc_spec f Q b hn i.op m n x hx,
    desc_spec f Q b hn i.op m n' x hx,
    desc_spec f Q b hn i.op m (n + n') x hx, map_add, map_add]

/-- The descended pairing is genuinely biadditive; integral linearity is automatic. -/
def linear (U : Cᵒᵖ) : P'.obj U →ₗ[ℤ] T.obj U →ₗ[ℤ] Q.obj.obj U :=
  LinearMap.mk₂ ℤ (desc f Q b hn U)
    (desc_add_left f Q b hn U)
    (by
      intro r m n
      exact (AddMonoidHom.mk' (fun m => desc f Q b hn U m n)
        (fun m m' => desc_add_left f Q b hn U m m' n)).map_zsmul r m)
    (desc_add_right f Q b hn U)
    (by
      intro r m n
      exact (AddMonoidHom.mk' (desc f Q b hn U m)
        (desc_add_right f Q b hn U m)).map_zsmul r n)
end LocalExtension


section PairingDescent
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Cᵒᵖ ⥤ RingCat.{w})
variable {M M' : RightPresheaf.{u, v, w, z} R}
variable {N N' : PresheafOfModules.{z} R}

/-- A morphism from the tensor presheaf gives its actual balanced pairing. -/
def pairingOfHom {Q : Cᵒᵖ ⥤ AddCommGrpCat.{z}} (h : presheaf R M N ⟶ Q) :
    Pairing R M N Q where
  app U := (mapPair (B := R.obj U)
    (AddMonoidHom.id (M.obj U)) (AddMonoidHom.id (N.obj U))).compr₂
      (h.app U).hom.toIntLinearMap
  balanced U a m n := congrArg (h.app U) (balance a m n)
  naturality i m n := by
    exact (NatTrans.naturality_apply h i (tmul _ _ _ m n)).symm

@[simp] theorem pairingOfHom_app {Q : Cᵒᵖ ⥤ AddCommGrpCat.{z}}
    (h : presheaf R M N ⟶ Q) (U : Cᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (pairingOfHom R h).app U m n = h.app U (tmul _ _ _ m n) := rfl

variable (f : M ⟶ M')
variable [PresheafOfModules.IsLocallyInjective J f] [PresheafOfModules.IsLocallySurjective J f]
variable (Q : Sheaf J AddCommGrpCat.{z}) (b : Pairing R M N Q.obj)

/-- Extend the first factor of a balanced pairing along a locally bijective module map. -/
def Pairing.extendLeft : Pairing R M' N Q.obj where
  app U := LocalExtension.linear (T := N.presheaf)
    ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality U
  balanced U a m n := by
    apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J
      ((PresheafOfModules.toPresheaf _).map f) m)
    rintro V i ⟨x, hx⟩
    change f.app _ x = M'.map i.op m at hx
    change Q.obj.map i.op (LocalExtension.desc (T := N.presheaf)
      ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality U (MulOpposite.op a • m) n) =
      Q.obj.map i.op (LocalExtension.desc (T := N.presheaf)
        ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality U m (a • n))
    rw [LocalExtension.desc_naturality, LocalExtension.desc_naturality]
    change LocalExtension.desc (T := N.presheaf)
      ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality _
        (M'.map i.op (MulOpposite.op a • m)) (N.map i.op n) =
      LocalExtension.desc (T := N.presheaf)
        ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality _
          (M'.map i.op m) (N.map i.op (a • n))
    erw [M'.map_smul, N.map_smul, ← hx, ← (f.app _).hom.map_smul,
      LocalExtension.desc_image, LocalExtension.desc_image]
    exact b.balanced _ (R.map i.op a) x (N.map i.op n)
  naturality i m n := LocalExtension.desc_naturality (T := N.presheaf)
    ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality i m n

@[simp] theorem Pairing.extendLeft_image (U : Cᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (b.extendLeft R f Q).app U (f.app U m) n = b.app U m n :=
  LocalExtension.desc_image (T := N.presheaf)
    ((PresheafOfModules.toPresheaf _).map f) Q b.app b.naturality U m n

variable (g : N ⟶ N')
variable [PresheafOfModules.IsLocallyInjective J g] [PresheafOfModules.IsLocallySurjective J g]

/-- Extend the second factor by the same local descent, with the additive inputs reversed. -/
def Pairing.extendRight : Pairing R M N' Q.obj where
  app U := (LocalExtension.linear (T := M.presheaf) ((PresheafOfModules.toPresheaf _).map g) Q
    (fun U => (b.app U).flip) (fun i n m => b.naturality i m n) U).flip
  balanced U a m n := by
    apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J
      ((PresheafOfModules.toPresheaf _).map g) n)
    rintro V i ⟨x, hx⟩
    change g.app _ x = N'.map i.op n at hx
    change Q.obj.map i.op (LocalExtension.desc (T := M.presheaf)
      ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
        (fun i n m => b.naturality i m n) U n (MulOpposite.op a • m)) =
      Q.obj.map i.op (LocalExtension.desc (T := M.presheaf)
        ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
          (fun i n m => b.naturality i m n) U (a • n) m)
    rw [LocalExtension.desc_naturality, LocalExtension.desc_naturality]
    change LocalExtension.desc (T := M.presheaf)
      ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
        (fun i n m => b.naturality i m n) _ (N'.map i.op n) (M.map i.op (MulOpposite.op a • m)) =
      LocalExtension.desc (T := M.presheaf)
        ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
          (fun i n m => b.naturality i m n) _ (N'.map i.op (a • n)) (M.map i.op m)
    erw [M.map_smul, N'.map_smul, ← hx, ← (g.app _).hom.map_smul,
      LocalExtension.desc_image, LocalExtension.desc_image]
    exact b.balanced _ (R.map i.op a) (M.map i.op m) x
  naturality i m n := LocalExtension.desc_naturality (T := M.presheaf)
    ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
      (fun i n m => b.naturality i m n) i n m

@[simp] theorem Pairing.extendRight_image (U : Cᵒᵖ) (m : M.obj U) (n : N.obj U) :
    (b.extendRight R Q g).app U m (g.app U n) = b.app U m n :=
  LocalExtension.desc_image (T := M.presheaf)
    ((PresheafOfModules.toPresheaf _).map g) Q (fun U => (b.app U).flip)
      (fun i n m => b.naturality i m n) U n m

/-- Tensoring a locally bijective first factor is inverted by additive sheafification. -/
theorem presheafMap_left_mem_W : J.W (presheafMap R f (𝟙 N)) := by
  intro T hT
  let Q : Sheaf J AddCommGrpCat.{z} := ⟨T, hT⟩
  constructor
  · intro a b hab
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro m n
    apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J
      ((PresheafOfModules.toPresheaf _).map f) m)
    rintro V i ⟨x, hx⟩
    change T.map i.op (a.app U (tmul _ _ _ m n)) = T.map i.op (b.app U (tmul _ _ _ m n))
    rw [← NatTrans.naturality_apply a, ← NatTrans.naturality_apply b]
    change a.app _ (restrict R M' N i.op (tmul _ _ _ m n)) =
      b.app _ (restrict R M' N i.op (tmul _ _ _ m n))
    rw [restrict_tmul]
    change f.app _ x = M'.map i.op m at hx
    erw [← hx]
    exact ConcreteCategory.congr_hom (congr_app hab (Opposite.op V))
      (tmul (R.obj (Opposite.op V)) (M.obj (Opposite.op V)) (N.obj (Opposite.op V)) x (N.map i.op n))
  · intro a
    refine ⟨pairingLift R ((pairingOfHom R a).extendLeft R f Q), ?_⟩
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro m n
    change (pairingLift R ((pairingOfHom R a).extendLeft R f Q)).app U
      ((presheafMap R f (𝟙 N)).app U (tmul _ _ _ m n)) = a.app U (tmul _ _ _ m n)
    rw [presheafMap_tmul, pairingLift_tmul]
    exact Pairing.extendLeft_image R f Q (pairingOfHom R a) U m n

/-- Tensoring a locally bijective second factor is inverted by additive sheafification. -/
theorem presheafMap_right_mem_W : J.W (presheafMap R (𝟙 M) g) := by
  intro T hT
  let Q : Sheaf J AddCommGrpCat.{z} := ⟨T, hT⟩
  constructor
  · intro a b hab
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro m n
    apply Q.isSeparated _ _ (Presheaf.imageSieve_mem J
      ((PresheafOfModules.toPresheaf _).map g) n)
    rintro V i ⟨x, hx⟩
    change T.map i.op (a.app U (tmul _ _ _ m n)) = T.map i.op (b.app U (tmul _ _ _ m n))
    rw [← NatTrans.naturality_apply a, ← NatTrans.naturality_apply b]
    change a.app _ (restrict R M N' i.op (tmul _ _ _ m n)) =
      b.app _ (restrict R M N' i.op (tmul _ _ _ m n))
    rw [restrict_tmul]
    change g.app _ x = N'.map i.op n at hx
    erw [← hx]
    exact ConcreteCategory.congr_hom (congr_app hab (Opposite.op V))
      (tmul (R.obj (Opposite.op V)) (M.obj (Opposite.op V)) (N.obj (Opposite.op V)) (M.map i.op m) x)
  · intro a
    refine ⟨pairingLift R ((pairingOfHom R a).extendRight R Q g), ?_⟩
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro m n
    change (pairingLift R ((pairingOfHom R a).extendRight R Q g)).app U
      ((presheafMap R (𝟙 M) g).app U (tmul _ _ _ m n)) = a.app U (tmul _ _ _ m n)
    rw [presheafMap_tmul, pairingLift_tmul]
    exact Pairing.extendRight_image R Q (pairingOfHom R a) g U m n
end PairingDescent


section SheafificationComparison
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

/-- Tensor sheafification for presheaf factors, using the same quotient as `sheaf`. -/
def associated (M : RightPresheaf.{u, v, w, z} R.obj) (N : PresheafOfModules.{z} R.obj) :
    Sheaf J AddCommGrpCat.{z} :=
  (presheafToSheaf J AddCommGrpCat.{z}).obj (presheaf R.obj M N)

/-- The usual fixed-ring module sheafification unit, with its ordinary underlying target. -/
def sheafificationUnit (S : Sheaf J RingCat.{w}) (P : PresheafOfModules.{z} S.obj) :
    P ⟶ ((PresheafOfModules.sheafification (𝟙 S.obj)).obj P).val :=
  PresheafOfModules.homMk (toSheafify J P.presheaf) (by
    intro U a m
    exact ((PresheafOfModules.toSheafify (𝟙 S.obj)
      (toSheafify J P.presheaf)).app U).hom.map_smul a m)

@[simp] theorem sheafificationUnit_toPresheaf (S : Sheaf J RingCat.{w})
    (P : PresheafOfModules.{z} S.obj) :
    (PresheafOfModules.toPresheaf _).map (sheafificationUnit S P) =
      toSheafify J P.presheaf := rfl

variable (M : RightPresheaf.{u, v, w, z} R.obj) (N : PresheafOfModules.{z} R.obj)

/-- The specified comparison induced by sheafifying the first (right-module) factor. -/
def relativeTensorSheafificationLeftMap :
    associated R M N ⟶ associated R
      ((PresheafOfModules.sheafification (𝟙 (oppositeSheaf R).obj)).obj M).val N :=
  (presheafToSheaf J AddCommGrpCat.{z}).map
    (presheafMap R.obj (sheafificationUnit (oppositeSheaf R) M) (𝟙 N))

/-- The first comparison is invertible by local representatives, separatedness, and gluing. -/
theorem relativeTensorSheafificationLeftMap_isIso :
    IsIso (relativeTensorSheafificationLeftMap R M N) := by
  haveI : PresheafOfModules.IsLocallyInjective J (sheafificationUnit (oppositeSheaf R) M) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J M.presheaf))
  haveI : PresheafOfModules.IsLocallySurjective J (sheafificationUnit (oppositeSheaf R) M) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J M.presheaf))
  exact (J.W_iff _).mp (presheafMap_left_mem_W R.obj (sheafificationUnit (oppositeSheaf R) M))

/-- The specified comparison induced by sheafifying the second (left-module) factor. -/
def relativeTensorSheafificationRightMap :
    associated R M N ⟶ associated R M
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj N).val :=
  (presheafToSheaf J AddCommGrpCat.{z}).map
    (presheafMap R.obj (𝟙 M) (sheafificationUnit R N))

/-- The second comparison follows from the same local descent with the inputs reversed. -/
theorem relativeTensorSheafificationRightMap_isIso :
    IsIso (relativeTensorSheafificationRightMap R M N) := by
  haveI : PresheafOfModules.IsLocallyInjective J (sheafificationUnit R N) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J N.presheaf))
  haveI : PresheafOfModules.IsLocallySurjective J (sheafificationUnit R N) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J N.presheaf))
  exact (J.W_iff _).mp (presheafMap_right_mem_W R.obj (sheafificationUnit R N))

/-- The two-factor comparison is the composite of the two specified one-factor maps. -/
def relativeTensorSheafificationMap : associated R M N ⟶
    sheaf R ((PresheafOfModules.sheafification (𝟙 (oppositeSheaf R).obj)).obj M)
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj N) :=
  relativeTensorSheafificationLeftMap R M N ≫
    relativeTensorSheafificationRightMap R
      ((PresheafOfModules.sheafification (𝟙 (oppositeSheaf R).obj)).obj M).val N

theorem relativeTensorSheafificationMap_isIso :
    IsIso (relativeTensorSheafificationMap R M N) := by
  haveI := relativeTensorSheafificationLeftMap_isIso R M N
  haveI := relativeTensorSheafificationRightMap_isIso R
    ((PresheafOfModules.sheafification (𝟙 (oppositeSheaf R).obj)).obj M).val N
  unfold relativeTensorSheafificationMap
  infer_instance

/-- The actual canonical two-factor identification; its invertibility has been proved above. -/
def relativeTensorSheafificationIso : associated R M N ≅
    sheaf R ((PresheafOfModules.sheafification (𝟙 (oppositeSheaf R).obj)).obj M)
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj N) :=
  letI := relativeTensorSheafificationMap_isIso R M N
  asIso (relativeTensorSheafificationMap R M N)

/-- Both units induce the same two-factor map directly on the balancing quotients. -/
theorem relativeTensorSheafificationMap_eq :
    relativeTensorSheafificationMap R M N =
      (presheafToSheaf J AddCommGrpCat.{z}).map
        (presheafMap R.obj (sheafificationUnit (oppositeSheaf R) M) (sheafificationUnit R N)) := by
  unfold relativeTensorSheafificationMap relativeTensorSheafificationLeftMap
    relativeTensorSheafificationRightMap
  rw [← Functor.map_comp, ← presheafMap_comp]
  simp
end SheafificationComparison

section AdditiveFunctors

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ RingCat.{w})

/-- Tensoring a right-module presheaf with a left-module presheaf is additive in the
right-module map. No commutativity of the coefficient ring is used. -/
theorem presheafMap_add_left
    {M M' : RightPresheaf.{u, v, w, z} R} {N N' : PresheafOfModules.{z} R}
    (f f' : M ⟶ M') (g : N ⟶ N') :
    presheafMap R (f + f') g = presheafMap R f g + presheafMap R f' g := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro m n
  change tmul _ _ _ (f.app U m + f'.app U m) (g.app U n) =
    tmul _ _ _ (f.app U m) (g.app U n) + tmul _ _ _ (f'.app U m) (g.app U n)
  exact (Module.Bimodule.RelativeTensor.tmulLeft (R := ℤ) (A := R.obj U)
    (g.app U n)).map_add _ _

/-- The same actual quotient map is additive in the left-module map. -/
theorem presheafMap_add_right
    {M M' : RightPresheaf.{u, v, w, z} R} {N N' : PresheafOfModules.{z} R}
    (f : M ⟶ M') (g g' : N ⟶ N') :
    presheafMap R f (g + g') = presheafMap R f g + presheafMap R f g' := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro m n
  change tmul _ _ _ (f.app U m) (g.app U n + g'.app U n) =
    tmul _ _ _ (f.app U m) (g.app U n) + tmul _ _ _ (f.app U m) (g'.app U n)
  exact (Module.Bimodule.RelativeTensor.tmulRight (R := ℤ) (A := R.obj U)
    (f.app U m)).map_add _ _

set_option backward.isDefEq.respectTransparency false in
/-- The curried presheaf tensor, with a right module in the first variable and a left
module in the second. This is the quotient used by `presheaf`, not a monoidal tensor. -/
def curriedPresheaf : RightPresheaf.{u, v, w, z} R ⥤
    PresheafOfModules.{z} R ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{z}) where
  obj M :=
    { obj := presheaf R M
      map g := presheafMap R (𝟙 M) g
      map_id N := presheafMap_id R
      map_comp g h := by simpa using presheafMap_comp R (𝟙 M) g (𝟙 M) h }
  map f :=
    { app N := presheafMap R f (𝟙 N)
      naturality := by
        intro N N' g
        simp only [← presheafMap_comp, Category.id_comp, Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact presheafMap_id R
  map_comp f g := by
    apply NatTrans.ext
    funext N
    simpa using presheafMap_comp R f (𝟙 N) g (𝟙 N)

instance curriedPresheaf_obj_additive (M : RightPresheaf.{u, v, w, z} R) :
    ((curriedPresheaf R).obj M).Additive where
  map_add := presheafMap_add_right R _ _ _

instance curriedPresheaf_additive : (curriedPresheaf R).Additive where
  map_add := by
    intro M M' f g
    apply NatTrans.ext
    funext N
    exact presheafMap_add_left R f g (𝟙 N)

variable {J : GrothendieckTopology C}
variable (S : Sheaf J RingCat.{w}) [HasSheafify J AddCommGrpCat.{z}]

set_option backward.isDefEq.respectTransparency false in
/-- The relative sheaf tensor with its first argument fixed. -/
def tensorLeft (M : RightModule.{u, v, w, z} S) :
    LeftModule.{u, v, w, z} S ⥤ Sheaf J AddCommGrpCat.{z} :=
  SheafOfModules.forget S ⋙ (curriedPresheaf S.obj).obj M.val ⋙
    presheafToSheaf J AddCommGrpCat.{z}

/-- The relative sheaf tensor with its second argument fixed. Here the varying argument
is a right module, so this functor is the one used to test flatness of a left module. -/
def tensorRight (N : LeftModule.{u, v, w, z} S) :
    RightModule.{u, v, w, z} S ⥤ Sheaf J AddCommGrpCat.{z} where
  obj M := sheaf S M N
  map f := (presheafToSheaf J AddCommGrpCat.{z}).map
    (presheafMap S.obj f.val (𝟙 N.val))
  map_id M := by
    change (presheafToSheaf J AddCommGrpCat.{z}).map
      (presheafMap S.obj (𝟙 M.val) (𝟙 N.val)) = _
    rw [presheafMap_id]
    exact (presheafToSheaf J AddCommGrpCat.{z}).map_id _
  map_comp f g := by
    change (presheafToSheaf J AddCommGrpCat.{z}).map
      (presheafMap S.obj (f.val ≫ g.val) (𝟙 N.val)) = _
    rw [← (presheafToSheaf J AddCommGrpCat.{z}).map_comp]
    congr 1
    simpa using presheafMap_comp S.obj f.val (𝟙 N.val) g.val (𝟙 N.val)

instance tensorLeft_additive (M : RightModule.{u, v, w, z} S) :
    (tensorLeft S M).Additive := by
  letI : (presheafToSheaf J AddCommGrpCat.{z}).Additive :=
    Functor.additive_of_preserves_binary_products _
  dsimp only [tensorLeft]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance tensorRight_additive (N : LeftModule.{u, v, w, z} S) :
    (tensorRight S N).Additive where
  map_add := by
    intro M M' f g
    letI : (presheafToSheaf J AddCommGrpCat.{z}).Additive :=
      Functor.additive_of_preserves_binary_products _
    change (presheafToSheaf J AddCommGrpCat.{z}).map
      (presheafMap S.obj (f.val + g.val) (𝟙 N.val)) = _
    rw [presheafMap_add_left, Functor.map_add]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The curried version of the actual relative sheaf tensor. Its source categories are
different even when the right and left underlying additive groups happen to agree. -/
def curried : RightModule.{u, v, w, z} S ⥤
    LeftModule.{u, v, w, z} S ⥤ Sheaf J AddCommGrpCat.{z} where
  obj := tensorLeft S
  map f :=
    { app N := (tensorRight S N).map f
      naturality := by
        intro N N' g
        change (presheafToSheaf J AddCommGrpCat.{z}).map
            (presheafMap S.obj (𝟙 _) g.val) ≫
          (presheafToSheaf J AddCommGrpCat.{z}).map
            (presheafMap S.obj f.val (𝟙 _)) =
          (presheafToSheaf J AddCommGrpCat.{z}).map
            (presheafMap S.obj f.val (𝟙 _)) ≫
            (presheafToSheaf J AddCommGrpCat.{z}).map
              (presheafMap S.obj (𝟙 _) g.val)
        simp only [← Functor.map_comp, ← presheafMap_comp,
          Category.id_comp, Category.comp_id] }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact (tensorRight S N).map_id M
  map_comp f g := by
    apply NatTrans.ext
    funext N
    exact (tensorRight S N).map_comp f g

instance curried_obj_additive (M : RightModule.{u, v, w, z} S) :
    ((curried S).obj M).Additive := tensorLeft_additive S M

instance curried_additive : (curried S).Additive where
  map_add := by
    intro M M' f g
    apply NatTrans.ext
    funext N
    exact (tensorRight S N).map_add

end AdditiveFunctors


/-! The pointwise tensor-Hom adjunction uses the same balancing quotient. These
constructions live here so that preservation of presheaf colimits does not depend
on the cell replacement consumer. -/
namespace Pointwise
open CategoryTheory.Limits
variable (A : Type w) [Ring A] (M : Type z) [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- Relative tensor with a fixed right module, in the left-module variable. -/
def moduleTensor : ModuleCat.{z} A ⥤ AddCommGrpCat.{z} where
  obj N := AddCommGrpCat.of (Product A M N)
  map g := AddCommGrpCat.ofHom (map (RingHom.id A) (AddMonoidHom.id M)
    g.hom.toAddMonoidHom (fun _ _ ↦ rfl) (fun a n ↦ g.hom.map_smul a n))
  map_id N := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl

/-- The left action on additive homomorphisms is precomposition by the right action. -/
abbrev moduleHomModule (Q : AddCommGrpCat.{z}) : Module A (M →+ Q) where
  smul a h := AddMonoidHom.mk' (fun m ↦ h (MulOpposite.op a • m))
    (fun m m' ↦ by rw [smul_add, map_add])
  one_smul h := by
    ext m
    change h (MulOpposite.op (1 : A) • m) = h m
    simp
  mul_smul a b h := by
    ext m
    change h (MulOpposite.op (a * b) • m) =
      h (MulOpposite.op b • (MulOpposite.op a • m))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero a := by ext m; rfl
  smul_add a h k := by ext m; rfl
  add_smul a b h := by
    ext m
    change h (MulOpposite.op (a + b) • m) =
      h (MulOpposite.op a • m) + h (MulOpposite.op b • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul h := by
    ext m
    change h (MulOpposite.op (0 : A) • m) = 0
    simp

/-- The additive Hom module with its explicit precomposition action. -/
abbrev moduleHomObj (Q : AddCommGrpCat.{z}) : ModuleCat.{z} A :=
  letI := moduleHomModule A M Q
  ModuleCat.of A (M →+ Q)

/-- Postcomposition on the explicit Hom modules. -/
abbrev moduleHom : AddCommGrpCat.{z} ⥤ ModuleCat.{z} A where
  obj := moduleHomObj A M
  map {X Y} h := by
    letI := moduleHomModule A M X
    letI := moduleHomModule A M Y
    exact ModuleCat.ofHom
      { toFun := fun g ↦ h.hom.comp g
        map_add' := by intro g g'; ext m; exact h.hom.map_add _ _
        map_smul' := by intros; ext m; rfl }
  map_id Q := by ext g m; rfl
  map_comp h k := by ext g m; rfl

/-- Currying a balanced map gives an actual left-linear map into the Hom module. -/
def moduleCurry (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A M).obj N ⟶ Q) : N ⟶ (moduleHom A M).obj Q := by
  letI := moduleHomModule A M Q
  exact ModuleCat.ofHom
    { toFun := fun n ↦ AddMonoidHom.mk'
        (fun m ↦ h (tmul A M N m n)) (fun m m' ↦ by
          exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulLeft
            (R := ℤ) (A := A) n).map_add m m')).trans (h.hom.map_add _ _))
      map_add' := by
        intro n n'
        ext m
        exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulRight
          (R := ℤ) (A := A) m).map_add n n')).trans (h.hom.map_add _ _)
      map_smul' := by
        intro a n
        ext m
        exact congrArg h (balance a m n).symm }

/-- The biadditive pairing obtained by evaluating a Hom-valued linear map. -/
def moduleUncurryPair (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) : M →ₗ[ℤ] N →ₗ[ℤ] Q := by
  letI := moduleHomModule A M Q
  let g' : N →ₗ[A] (M →+ Q) := g.hom
  exact LinearMap.mk₂ ℤ (fun m n ↦ g' n m)
    (fun m m' n ↦ (g' n).map_add m m')
    (fun c m n ↦ (g' n).map_zsmul c m)
    (fun m n n' ↦ congrArg (fun k : M →+ Q ↦ k m) (g'.map_add n n'))
    (fun c m n ↦ congrArg (fun k : M →+ Q ↦ k m) (map_zsmul g' c n))

/-- Evaluation descends through the balancing quotient. -/
def moduleUncurry (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) : (moduleTensor A M).obj N ⟶ Q := by
  letI := moduleHomModule A M Q
  let g' : N →ₗ[A] (M →+ Q) := g.hom
  exact AddCommGrpCat.ofHom (lift (moduleUncurryPair A M N Q g) (fun a m n ↦ by
    exact (congrArg (fun k : M →+ Q ↦ k m) (g'.map_smul a n)).symm)).toAddMonoidHom

@[simp] theorem moduleCurry_apply (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A M).obj N ⟶ Q) (n : N) (m : M) :
    moduleCurry A M N Q h n m = h (tmul A M N m n) := rfl

@[simp] theorem moduleUncurry_tmul (N : ModuleCat.{z} A) (Q : AddCommGrpCat.{z})
    (g : N ⟶ (moduleHom A M).obj Q) (m : M) (n : N) :
    moduleUncurry A M N Q g (tmul A M N m n) = g n m := rfl

/-- Relative tensor is a left adjoint, with both currying maps specified explicitly. -/
def moduleTensorAdjunction : moduleTensor A M ⊣ moduleHom A M :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N Q ↦
        { toFun := moduleCurry A M N Q
          invFun := moduleUncurry A M N Q
          left_inv := by
            intro h
            apply AddCommGrpCat.hom_ext
            apply hom_ext
            intros
            rfl
          right_inv := by intro g; ext n m; rfl }
      homEquiv_naturality_left_symm := by
        intro N' N Q f g
        apply AddCommGrpCat.hom_ext
        apply hom_ext
        intros
        rfl
      homEquiv_naturality_right := by intros; ext n m; rfl }


instance moduleTensor_preservesColimits :
    PreservesColimitsOfSize.{z, z} (moduleTensor A M) :=
  (moduleTensorAdjunction A M).leftAdjoint_preservesColimits

end Pointwise

namespace PointwiseRight
open CategoryTheory.Limits
variable (A : Type w) [Ring A] (N : Type z) [AddCommGroup N] [Module A N]

/-- Relative tensor with a fixed left module, in the right-module variable. -/
def moduleTensor : ModuleCat.{z} Aᵐᵒᵖ ⥤ AddCommGrpCat.{z} where
  obj M := AddCommGrpCat.of (Product A M N)
  map g := AddCommGrpCat.ofHom (map (RingHom.id A) g.hom.toAddMonoidHom
    (AddMonoidHom.id N) (fun a m ↦ g.hom.map_smul (MulOpposite.op a) m) (fun _ _ ↦ rfl))
  map_id M := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl

/-- The right action on additive homomorphisms is precomposition by the left action. -/
abbrev moduleHomModule (Q : AddCommGrpCat.{z}) : Module Aᵐᵒᵖ (N →+ Q) where
  smul a h := AddMonoidHom.mk' (fun m ↦ h (a.unop • m))
    (fun m m' ↦ by rw [smul_add, map_add])
  one_smul h := by
    ext m
    change h (MulOpposite.unop (1 : Aᵐᵒᵖ) • m) = h m
    simp
  mul_smul a b h := by
    ext m
    change h (MulOpposite.unop (a * b) • m) =
      h (b.unop • (a.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero a := by ext m; rfl
  smul_add a h k := by ext m; rfl
  add_smul a b h := by
    ext m
    change h (MulOpposite.unop (a + b) • m) =
      h (a.unop • m) + h (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul h := by
    ext m
    change h (MulOpposite.unop (0 : Aᵐᵒᵖ) • m) = 0
    simp

/-- The additive Hom module with its explicit precomposition action. -/
abbrev moduleHomObj (Q : AddCommGrpCat.{z}) : ModuleCat.{z} Aᵐᵒᵖ :=
  letI := moduleHomModule A N Q
  ModuleCat.of Aᵐᵒᵖ (N →+ Q)

/-- Postcomposition on the explicit Hom modules. -/
abbrev moduleHom : AddCommGrpCat.{z} ⥤ ModuleCat.{z} Aᵐᵒᵖ where
  obj := moduleHomObj A N
  map {X Y} h := by
    letI := moduleHomModule A N X
    letI := moduleHomModule A N Y
    exact ModuleCat.ofHom
      { toFun := fun g ↦ h.hom.comp g
        map_add' := by intro g g'; ext m; exact h.hom.map_add _ _
        map_smul' := by intros; ext m; rfl }
  map_id Q := by ext g m; rfl
  map_comp h k := by ext g m; rfl

/-- Currying out of the actual quotient, in the right-module variable. -/
def moduleCurry (M : ModuleCat.{z} Aᵐᵒᵖ) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A N).obj M ⟶ Q) : M ⟶ (moduleHom A N).obj Q := by
  letI := moduleHomModule A N Q
  exact ModuleCat.ofHom
    { toFun := fun m ↦ AddMonoidHom.mk'
        (fun n ↦ h (tmul A M N m n)) (fun n n' ↦ by
          exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulRight
            (R := ℤ) (A := A) m).map_add n n')).trans (h.hom.map_add _ _))
      map_add' := by
        intro m m'
        ext n
        exact (congrArg h ((Module.Bimodule.RelativeTensor.tmulLeft
          (R := ℤ) (A := A) n).map_add m m')).trans (h.hom.map_add _ _)
      map_smul' := by
        intro a m
        ext n
        exact congrArg h (balance a.unop m n) }

/-- Evaluation gives the biadditive pairing. -/
def moduleUncurryPair (M : ModuleCat.{z} Aᵐᵒᵖ) (Q : AddCommGrpCat.{z})
    (g : M ⟶ (moduleHom A N).obj Q) : M →ₗ[ℤ] N →ₗ[ℤ] Q := by
  letI := moduleHomModule A N Q
  let g' : M →ₗ[Aᵐᵒᵖ] (N →+ Q) := g.hom
  exact LinearMap.mk₂ ℤ (fun m n ↦ g' m n)
    (fun m m' n ↦ congrArg (fun k : N →+ Q ↦ k n) (g'.map_add m m'))
    (fun c m n ↦ congrArg (fun k : N →+ Q ↦ k n) (map_zsmul g' c m))
    (fun m n n' ↦ (g' m).map_add n n')
    (fun c m n ↦ (g' m).map_zsmul c n)

/-- The actual balanced quotient descent. -/
def moduleUncurry (M : ModuleCat.{z} Aᵐᵒᵖ) (Q : AddCommGrpCat.{z})
    (g : M ⟶ (moduleHom A N).obj Q) : (moduleTensor A N).obj M ⟶ Q := by
  letI := moduleHomModule A N Q
  let g' : M →ₗ[Aᵐᵒᵖ] (N →+ Q) := g.hom
  exact AddCommGrpCat.ofHom (lift (moduleUncurryPair A N M Q g) (fun a m n ↦ by
    exact congrArg (fun k : N →+ Q ↦ k n)
      (g'.map_smul (MulOpposite.op a) m))).toAddMonoidHom

@[simp] theorem moduleCurry_apply (M : ModuleCat.{z} Aᵐᵒᵖ) (Q : AddCommGrpCat.{z})
    (h : (moduleTensor A N).obj M ⟶ Q) (m : M) (n : N) :
    moduleCurry A N M Q h m n = h (tmul A M N m n) := rfl

@[simp] theorem moduleUncurry_tmul (M : ModuleCat.{z} Aᵐᵒᵖ) (Q : AddCommGrpCat.{z})
    (g : M ⟶ (moduleHom A N).obj Q) (m : M) (n : N) :
    moduleUncurry A N M Q g (tmul A M N m n) = g m n := rfl

/-- Relative tensor is a left adjoint, with both currying maps specified explicitly. -/
def moduleTensorAdjunction : moduleTensor A N ⊣ moduleHom A N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M Q ↦
        { toFun := moduleCurry A N M Q
          invFun := moduleUncurry A N M Q
          left_inv := by
            intro h
            apply AddCommGrpCat.hom_ext
            apply hom_ext
            intros
            rfl
          right_inv := by intro g; ext n m; rfl }
      homEquiv_naturality_left_symm := by
        intro M' M Q f g
        apply AddCommGrpCat.hom_ext
        apply hom_ext
        intros
        rfl
      homEquiv_naturality_right := by intros; ext n m; rfl }


instance moduleTensor_preservesColimits :
    PreservesColimitsOfSize.{z, z} (moduleTensor A N) :=
  (moduleTensorAdjunction A N).leftAdjoint_preservesColimits

end PointwiseRight

section PresheafColimits
open CategoryTheory.Limits
variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ RingCat.{w}) (M : RightPresheaf.{u, v, w, z} R)

/-- Evaluation of the actual tensor presheaf is tensor over the evaluated ring. -/
def tensorEvaluationIso (U : Cᵒᵖ) :
    (curriedPresheaf R).obj M ⋙ (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat).obj U ≅
      PresheafOfModules.evaluation R U ⋙ Pointwise.moduleTensor (R.obj U) (M.obj U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- Arbitrary small colimits are preserved before sheafification. The proof is
pointwise and uses the explicit balanced tensor-Hom adjunction. -/
instance curriedPresheaf_obj_preservesColimits :
    PreservesColimitsOfSize.{z, z} ((curriedPresheaf R).obj M) where
  preservesColimitsOfShape {K} := by
    intro _
    apply preservesColimitsOfShape_of_evaluation
    intro U
    exact preservesColimitsOfShape_of_natIso (tensorEvaluationIso R M U).symm

/-- The canonical presheaf colimit comparison, oriented toward tensor of the colimit. -/
def presheafTensorColimitIso {K : Type z} [Category.{z} K]
    (F : K ⥤ PresheafOfModules.{z} R) :
    colimit (F ⋙ (curriedPresheaf R).obj M) ≅
      presheaf R M (colimit F) :=
  (preservesColimitIso ((curriedPresheaf R).obj M) F).symm

/-- The comparison is induced by the actual colimit inclusions. -/
@[reassoc (attr := simp)]
theorem presheafTensorColimitIso_ι {K : Type z} [Category.{z} K]
    (F : K ⥤ PresheafOfModules.{z} R) (k : K) :
    colimit.ι (F ⋙ (curriedPresheaf R).obj M) k ≫
      (presheafTensorColimitIso R M F).hom =
        presheafMap R (𝟙 M) (colimit.ι F k) :=
  ι_preservesColimitIso_inv _ _ _

/-- Evaluation of tensor with its left-module factor fixed. -/
def tensorRightEvaluationIso (N : PresheafOfModules.{z} R) (U : Cᵒᵖ) :
    (curriedPresheaf R).flip.obj N ⋙ (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat).obj U ≅
      PresheafOfModules.evaluation (oppositePresheaf R) U ⋙
        PointwiseRight.moduleTensor (R.obj U) (N.obj U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

instance curriedPresheaf_flip_obj_preservesColimits (N : PresheafOfModules.{z} R) :
    PreservesColimitsOfSize.{z, z} ((curriedPresheaf R).flip.obj N) where
  preservesColimitsOfShape {K} := by
    intro _
    apply preservesColimitsOfShape_of_evaluation
    intro U
    letI : PreservesColimitsOfShape K
        (PointwiseRight.moduleTensor (R.obj U) (N.obj U)) :=
      (PointwiseRight.moduleTensorAdjunction (R.obj U) (N.obj U)).leftAdjoint_preservesColimits.preservesColimitsOfShape
    letI : PreservesColimitsOfShape K
        (PresheafOfModules.evaluation.{z} (oppositePresheaf R) U) := inferInstance
    exact preservesColimitsOfShape_of_natIso (tensorRightEvaluationIso R N U).symm

end PresheafColimits

section SheafColimits
open CategoryTheory.Limits
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (S : Sheaf J RingCat.{w}) [HasSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
variable (M : RightModule.{u, v, w, z} S)

/-- Naturality of the specified module sheafification unit. -/
theorem sheafificationUnit_naturality
    {P Q : PresheafOfModules.{z} S.obj} (f : P ⟶ Q) :
    f ≫ sheafificationUnit S Q = sheafificationUnit S P ≫
      ((PresheafOfModules.sheafification (𝟙 S.obj)).map f).val := by
  apply (PresheafOfModules.toPresheaf _).map_injective
  exact toSheafify_naturality J ((PresheafOfModules.toPresheaf _).map f)

/-- Sheafifying the varying factor commutes with the actual tensor sheaf.
The comparison is induced by the module sheafification unit, whose local
bijectivity was used to prove invertibility. -/
def tensorLeftSheafificationIso :
    (curriedPresheaf S.obj).obj M.val ⋙ presheafToSheaf J AddCommGrpCat.{z} ≅
      PresheafOfModules.sheafification (𝟙 S.obj) ⋙ tensorLeft S M :=
  NatIso.ofComponents (fun P =>
    letI := relativeTensorSheafificationRightMap_isIso S M.val P
    asIso (relativeTensorSheafificationRightMap S M.val P)) (by
      intro P Q f
      change (presheafToSheaf J AddCommGrpCat).map (presheafMap S.obj (𝟙 M.val) f) ≫
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj (𝟙 M.val) (sheafificationUnit S Q)) =
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj (𝟙 M.val) (sheafificationUnit S P)) ≫
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj (𝟙 M.val)
            ((PresheafOfModules.sheafification (𝟙 S.obj)).map f).val)
      simp only [← Functor.map_comp, ← presheafMap_comp, Category.id_comp]
      rw [sheafificationUnit_naturality])

/-- Fixed-right-module tensor preserves colimits of small diagrams of left
module sheaves. This transports the pointwise result through the proved
sheafification comparison and the reflective module sheafification adjunction. -/
instance tensorLeft_preservesColimits :
    PreservesColimitsOfSize.{z, z} (tensorLeft S M) where
  preservesColimitsOfShape {K} := by
    intro _
    let L := PresheafOfModules.sheafification (𝟙 S.obj)
    let I := SheafOfModules.forget S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)
    let H := tensorLeft S M
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)
    letI : PreservesColimitsOfSize.{z, z} L := adj.leftAdjoint_preservesColimits
    letI : PreservesColimitsOfSize.{z, z} (L ⋙ H) :=
      preservesColimits_of_natIso (tensorLeftSheafificationIso S M)
    exact ⟨fun {F} => by
      let hc := colimit.isColimit (F ⋙ I)
      letI : PreservesColimit ((F ⋙ I) ⋙ L) H :=
        preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves L hc) (isColimitOfPreserves (L ⋙ H) hc)
      exact preservesColimit_of_iso_diagram (K₁ := (F ⋙ I) ⋙ L) H
        (Functor.isoWhiskerLeft F (asIso adj.counit))⟩

/-- The canonical comparison for the sheaf tensor, with its inverse justified by
`tensorLeft_preservesColimits`. -/
def tensorLeftColimitIso {K : Type z} [Category.{z} K]
    (F : K ⥤ LeftModule.{u, v, w, z} S) :
    colimit (F ⋙ tensorLeft S M) ≅ (tensorLeft S M).obj (colimit F) :=
  (preservesColimitIso (tensorLeft S M) F).symm

@[reassoc (attr := simp)]
theorem tensorLeftColimitIso_ι {K : Type z} [Category.{z} K]
    (F : K ⥤ LeftModule.{u, v, w, z} S) (k : K) :
    colimit.ι (F ⋙ tensorLeft S M) k ≫ (tensorLeftColimitIso S M F).hom =
      (tensorLeft S M).map (colimit.ι F k) :=
  ι_preservesColimitIso_inv _ _ _

/-- The sequential case, independent of the universe of module sections. -/
instance tensorLeft_preservesSequentialColimits :
    PreservesColimitsOfShape ℕ (tensorLeft S M) := by
  letI := preservesSmallestColimits_of_preservesColimits (tensorLeft S M)
  infer_instance

/-- The canonical comparison for an actual sequential diagram. -/
def tensorLeftSequentialColimitIso (F : ℕ ⥤ LeftModule.{u, v, w, z} S) :
    colimit (F ⋙ tensorLeft S M) ≅ (tensorLeft S M).obj (colimit F) :=
  (preservesColimitIso (tensorLeft S M) F).symm

@[reassoc (attr := simp)]
theorem tensorLeftSequentialColimitIso_ι (F : ℕ ⥤ LeftModule.{u, v, w, z} S) (k : ℕ) :
    colimit.ι (F ⋙ tensorLeft S M) k ≫ (tensorLeftSequentialColimitIso S M F).hom =
      (tensorLeft S M).map (colimit.ι F k) :=
  ι_preservesColimitIso_inv _ _ _

/-- On a tensor from a stage, the comparison applies the module colimit inclusion
in the varying factor. -/
theorem tensorLeftSequentialColimitIso_ι_tmul
    (F : ℕ ⥤ LeftModule.{u, v, w, z} S) (k : ℕ) (U : Cᵒᵖ)
    (m : M.val.obj U) (n : (F.obj k).val.obj U) :
    ((colimit.ι (F ⋙ tensorLeft S M) k ≫
      (tensorLeftSequentialColimitIso S M F).hom).hom.app U)
        (sheafTmul S M (F.obj k) U m n) =
      sheafTmul S M (colimit F) U m ((colimit.ι F k).val.app U n) := by
  rw [tensorLeftSequentialColimitIso_ι]
  exact sheafTmul_map S (𝟙 M) (colimit.ι F k) U m n

variable (N : LeftModule.{u, v, w, z} S)

local instance oppositeIdentity_locallyInjective :
    Presheaf.IsLocallyInjective J (𝟙 (oppositeSheaf S).obj) :=
  Presheaf.isLocallyInjective_of_injective J _ (fun _ => Function.injective_id)

local instance oppositeIdentity_locallySurjective :
    Presheaf.IsLocallySurjective J (𝟙 (oppositeSheaf S).obj) := by
  infer_instance

/-- The first-factor comparison uses the same explicit locally bijective unit. -/
def tensorRightSheafificationIso :
    (curriedPresheaf S.obj).flip.obj N.val ⋙ presheafToSheaf J AddCommGrpCat.{z} ≅
      PresheafOfModules.sheafification (J := J) (R := oppositeSheaf S) (𝟙 (oppositeSheaf S).obj) ⋙ tensorRight S N :=
  NatIso.ofComponents (fun P =>
    letI := relativeTensorSheafificationLeftMap_isIso S P N.val
    asIso (relativeTensorSheafificationLeftMap S P N.val)) (by
      intro P Q f
      change (presheafToSheaf J AddCommGrpCat).map (presheafMap S.obj f (𝟙 N.val)) ≫
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj (sheafificationUnit (oppositeSheaf S) Q) (𝟙 N.val)) =
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj (sheafificationUnit (oppositeSheaf S) P) (𝟙 N.val)) ≫
        (presheafToSheaf J AddCommGrpCat).map
          (presheafMap S.obj
            ((PresheafOfModules.sheafification (J := J) (R := oppositeSheaf S) (𝟙 (oppositeSheaf S).obj)).map f).val (𝟙 N.val))
      simp only [← Functor.map_comp, ← presheafMap_comp, Category.id_comp]
      apply congrArg (presheafToSheaf J AddCommGrpCat).map
      exact congrArg (fun h => presheafMap S.obj h (𝟙 N.val))
        (sheafificationUnit_naturality (oppositeSheaf S) f))

/-- In particular tensor with a fixed left module preserves cokernels. -/
instance tensorRight_preservesColimits :
    PreservesColimitsOfSize.{z, z} (tensorRight S N) where
  preservesColimitsOfShape {K} := by
    intro _
    let L := PresheafOfModules.sheafification (J := J) (R := oppositeSheaf S) (𝟙 (oppositeSheaf S).obj)
    let I := SheafOfModules.forget (oppositeSheaf S) ⋙
      PresheafOfModules.restrictScalars (𝟙 (oppositeSheaf S).obj)
    let H := tensorRight S N
    let adj := PresheafOfModules.sheafificationAdjunction (J := J) (R := oppositeSheaf S) (𝟙 (oppositeSheaf S).obj)
    letI : PreservesColimitsOfSize.{z, z} L := adj.leftAdjoint_preservesColimits
    letI : PreservesColimitsOfSize.{z, z} ((curriedPresheaf S.obj).flip.obj N.val) :=
      curriedPresheaf_flip_obj_preservesColimits S.obj N.val
    letI : PreservesColimitsOfSize.{z, z} (L ⋙ H) :=
      preservesColimits_of_natIso (tensorRightSheafificationIso S N)
    exact ⟨fun {F} => by
      let hc := colimit.isColimit (F ⋙ I)
      letI : PreservesColimit ((F ⋙ I) ⋙ L) H :=
        preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves L hc) (isColimitOfPreserves (L ⋙ H) hc)
      exact preservesColimit_of_iso_diagram (K₁ := (F ⋙ I) ⋙ L) H
        (Functor.isoWhiskerLeft F (asIso adj.counit))⟩

theorem tensorRight_preservesCokernel {P Q : RightModule.{u, v, w, z} S} (f : P ⟶ Q) :
    PreservesColimit (parallelPair f 0) (tensorRight S N) := by
  letI := preservesSmallestColimits_of_preservesColimits (tensorRight S N)
  infer_instance

end SheafColimits

namespace CoefficientChange

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})

/-- Taking opposites commutes with lifting coefficients: `up (op a)` maps to `op (up a)`. -/
def oppositeLiftIso :
    SheafOfModules.CoefficientLift.ring.{u, v, w, z} (oppositeSheaf R) ≅
      oppositeSheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ RingEquiv.toRingCatIso
      { toFun := fun a ↦ MulOpposite.op (ULift.up a.down.unop)
        invFun := fun a ↦ ULift.up (MulOpposite.op a.unop.down)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl })
    (by intros; ext a; rfl))

/-- Coefficient lifting for right modules uses the explicit opposite/lift comparison. -/
def rightEquivalence :
    RightModule.{u, v, w, max w z} R ≌
      RightModule.{u, v, max w z, max w z}
        (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R) :=
  (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} (oppositeSheaf R)).trans
    (SheafOfModules.Restriction.equivalenceOfIso (oppositeLiftIso R))

instance rightEquivalence_functor_additive : (rightEquivalence.{u, v, w, z} R).functor.Additive where
  map_add := by intros; ext U m; rfl

instance rightEquivalence_inverse_additive : (rightEquivalence.{u, v, w, z} R).inverse.Additive where
  map_add := by intros; ext U m; rfl

variable (M : RightModule.{u, v, w, max w z} R)
variable (N : LeftModule.{u, v, w, max w z} R)

/-- The relative balancing quotients have explicit inverse maps fixing pure tensors.
Only the scalar action changes; the additive carriers and the output universe agree. -/
def presheafIso :
    presheaf R.obj M.val N.val ≅
      presheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj
        ((rightEquivalence R).functor.obj M).val
        ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val :=
  NatIso.ofComponents
    (fun U ↦
      { hom := AddCommGrpCat.ofHom
          (lift (A := R.obj.obj U) (M := M.val.obj U) (N := N.val.obj U)
            (mapPair (B := (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
              (M' := ((rightEquivalence R).functor.obj M).val.obj U)
              (N' := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val.obj U)
              (AddMonoidHom.id _) (AddMonoidHom.id _))
            (fun a m n ↦ balance
              (M := ((rightEquivalence R).functor.obj M).val.obj U)
              (N := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val.obj U)
              (ULift.up a) m n)).toAddMonoidHom
        inv := AddCommGrpCat.ofHom
          (lift (A := (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
            (M := ((rightEquivalence R).functor.obj M).val.obj U)
            (N := ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val.obj U)
            (mapPair (B := R.obj.obj U) (M' := M.val.obj U) (N' := N.val.obj U)
              (AddMonoidHom.id _) (AddMonoidHom.id _))
            (fun a m n ↦ balance (M := M.val.obj U) (N := N.val.obj U) a.down m n)).toAddMonoidHom
        hom_inv_id := by
          apply AddCommGrpCat.hom_ext
          apply hom_ext
          intros
          rfl
        inv_hom_id := by
          apply AddCommGrpCat.hom_ext
          apply hom_ext
          intros
          rfl })
    (by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply hom_ext
      intros
      rfl)

@[simp]
theorem presheafIso_hom_tmul (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (presheafIso R M N).hom.app U (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n) =
      tmul ((SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
        (((rightEquivalence R).functor.obj M).val.obj U)
        (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val.obj U)
        m n := rfl

@[simp]
theorem presheafIso_inv_tmul (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (presheafIso R M N).inv.app U
        (tmul ((SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj.obj U)
          (((rightEquivalence R).functor.obj M).val.obj U)
          (((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N).val.obj U)
          m n) =
      tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n := rfl

variable [HasWeakSheafify J AddCommGrpCat.{max w z}]

/-- Coefficient lifting commutes with the actual right-left sheaf tensor over any ring. -/
def sheafIso :
    sheaf R M N ≅
      sheaf (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)
        ((rightEquivalence R).functor.obj M)
        ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N) :=
  (presheafToSheaf J AddCommGrpCat.{max w z}).mapIso (presheafIso R M N)

/-- The comparison commutes with maps of both module factors. -/
@[reassoc]
theorem sheafIso_naturality
    {M' : RightModule.{u, v, w, max w z} R}
    {N' : LeftModule.{u, v, w, max w z} R} (f : M ⟶ M') (g : N ⟶ N') :
    (bifunctor.{u, v, w, max w z} R).map (X := (M, N)) (Y := (M', N')) (f, g) ≫
        (sheafIso.{u, v, w, z} R M' N').hom =
      (sheafIso.{u, v, w, z} R M N).hom ≫
        (bifunctor.{u, v, max w z, max w z}
          (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R)).map
          (X := ((rightEquivalence.{u, v, w, z} R).functor.obj M,
            (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N))
          (Y := ((rightEquivalence.{u, v, w, z} R).functor.obj M',
            (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.obj N'))
          ((rightEquivalence R).functor.map f,
            (SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.map g) := by
  change (presheafToSheaf J AddCommGrpCat.{max w z}).map (presheafMap R.obj f.val g.val) ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map (presheafIso R M' N').hom =
    (presheafToSheaf J AddCommGrpCat.{max w z}).map (presheafIso R M N).hom ≫
      (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (presheafMap (SheafOfModules.CoefficientLift.ring.{u, v, w, z} R).obj
          ((rightEquivalence R).functor.map f).val
          ((SheafOfModules.CoefficientLift.equivalence.{u, v, w, z} R).functor.map g).val)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intros
  rfl

end CoefficientChange

/-! Restriction of the right factor and extension of the left factor. -/
namespace ScalarExtension

open PresheafOfModules.SameSiteTensorExtension.General

section Modules

variable {A B : Type w} [Ring A] [Ring B] (φ : A →+* B)
variable (N : Type (max w z)) [AddCommGroup N] [Module Bᵐᵒᵖ N]
  (M : ModuleCat.{max w z} A)

/-- The right module with the same additive group and action through the coefficient map. -/
abbrev restrictRightModule : ModuleCat.{max w z} Aᵐᵒᵖ :=
  (ModuleCat.restrictScalars φ.op).obj (ModuleCat.of Bᵐᵒᵖ N)

/-- The balanced pairing, curried into the actual additive Hom module. -/
def generatorCurry : M ⟶ (ModuleCat.restrictScalars φ).obj
    (Pointwise.moduleHomObj B N (AddCommGrpCat.of (Product A (restrictRightModule φ N) M))) := by
  letI := Pointwise.moduleHomModule B N
    (AddCommGrpCat.of (Product A (restrictRightModule φ N) M))
  exact ModuleCat.ofHom (X := M)
    (Y := (ModuleCat.restrictScalars φ).obj
      (Pointwise.moduleHomObj B N (AddCommGrpCat.of (Product A (restrictRightModule φ N) M))))
    { toFun := fun m ↦ (Module.Bimodule.RelativeTensor.tmulLeft
        (R := ℤ) (A := A) (M := restrictRightModule φ N) m).toAddMonoidHom
      map_add' := by
        intro m m'
        apply AddMonoidHom.ext
        intro n
        exact (Module.Bimodule.RelativeTensor.tmulRight
          (R := ℤ) (A := A) (N := M) n).map_add m m'
      map_smul' := by
        intro a m
        apply AddMonoidHom.ext
        intro n
        exact (balance (A := A) (M := restrictRightModule φ N) a n m).symm }

/-- `n ⊗ (b · [m]) ↦ (n · b) ⊗ m`, by quotient descent and tensor-Hom currying. -/
def moduleHom :
    AddCommGrpCat.of (Product B N (moduleObj φ M)) ⟶
      AddCommGrpCat.of (Product A (restrictRightModule φ N) M) :=
  Pointwise.moduleUncurry B N (moduleObj φ M) _
    (moduleHomFrom φ (generatorCurry φ N M))

/-- The reverse map is induced by the specified scalar-extension unit. -/
def moduleInv :
    AddCommGrpCat.of (Product A (restrictRightModule φ N) M) ⟶
      AddCommGrpCat.of (Product B N (moduleObj φ M)) :=
  AddCommGrpCat.ofHom (map φ (AddMonoidHom.id N)
    (moduleUnit φ M).hom.toAddMonoidHom
    (fun _ _ ↦ rfl) (fun a m ↦ (moduleUnit φ M).hom.map_smul a m))

@[simp]
theorem moduleHom_generator (n : N) (m : M) :
    moduleHom φ N M (tmul B N (moduleObj φ M) n (generator φ M m)) =
      tmul A (restrictRightModule φ N) M n m := by
  change moduleHomFrom φ (generatorCurry φ N M) (generator φ M m) n = _
  rw [moduleHomFrom_generator] <;> rfl

/-- The full balanced-generator formula, with the extended coefficient acting on the right. -/
theorem moduleHom_smul_generator (b : B) (n : N) (m : M) :
    moduleHom φ N M (tmul B N (moduleObj φ M) n (b • generator φ M m)) =
      tmul A (restrictRightModule φ N) M (MulOpposite.op b • n) m := by
  rw [← balance, moduleHom_generator]

@[simp]
theorem moduleInv_tmul (n : N) (m : M) :
    moduleInv φ N M (tmul A (restrictRightModule φ N) M n m) =
      tmul B N (moduleObj φ M) n (generator φ M m) := rfl

/-- Balanced maps out of an extended factor are fixed by their values on `n ⊗ [m]`.
This uses the presentation's proved linear-map extensionality, not a choice of representatives. -/
theorem module_generator_ext {Q : AddCommGrpCat.{max w z}}
    {f g : AddCommGrpCat.of (Product B N (moduleObj φ M)) ⟶ Q}
    (h : ∀ n m, f (tmul B N (moduleObj φ M) n (generator φ M m)) =
      g (tmul B N (moduleObj φ M) n (generator φ M m))) : f = g := by
  apply ((Pointwise.moduleTensorAdjunction B N).homEquiv (moduleObj φ M) Q).injective
  apply module_hom_ext
  intro m
  ext n
  exact h n m

/-- Associativity of right-left tensor with arbitrary (possibly noncommutative) scalar extension.
Both maps are the quotient maps above; the inverse laws are checked on balanced generators. -/
def moduleIso :
    AddCommGrpCat.of (Product B N (moduleObj φ M)) ≅
      AddCommGrpCat.of (Product A (restrictRightModule φ N) M) where
  hom := moduleHom φ N M
  inv := moduleInv φ N M
  hom_inv_id := by
    apply module_generator_ext φ N M
    intro n m
    change moduleInv φ N M (moduleHom φ N M _) = _
    rw [moduleHom_generator, moduleInv_tmul]
    rfl
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro n m
    change moduleHom φ N M (moduleInv φ N M
      (tmul A (restrictRightModule φ N) M n m)) =
        tmul A (restrictRightModule φ N) M n m
    rw [moduleInv_tmul, moduleHom_generator]

end Modules

section Presheaves

variable {C : Type u} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S)

/-- The given ring morphism on opposite presheaves, componentwise `RingHom.op`. -/
def oppositeMap : oppositePresheaf R ⟶ oppositePresheaf S :=
  Functor.whiskerRight α oppositeRingFunctor

/-- Restriction in the right-module variable retains all sections and restriction functions. -/
abbrev restrictRightPresheaf : RightPresheaf.{u, v, w, max w z} S ⥤
    RightPresheaf.{u, v, w, max w z} R :=
  PresheafOfModules.restrictScalars (oppositeMap α)

variable (N : RightPresheaf.{u, v, w, max w z} S)
  (M : PresheafOfModules.{max w z} R)

/-- Objectwise associativity, oriented as insertion of the extension unit. -/
def presheafUnitIso :
    presheaf R ((restrictRightPresheaf α).obj N) M ≅
      presheaf S N ((WithSectionUniverse.functor α).obj M) :=
  NatIso.ofComponents
    (fun U ↦ (moduleIso (α.app U).hom (N.obj U) (M.obj U)).symm)
    (by
      intro U V i
      apply AddCommGrpCat.hom_ext
      apply hom_ext
      intro n m
      change tmul (S.obj V) (N.obj V) (moduleObj (α.app V).hom (M.obj V))
          (N.map i n) (generator (α.app V).hom (M.obj V) (M.map i m)) =
        tmul (S.obj V) (N.obj V) (moduleObj (α.app V).hom (M.obj V))
          (N.map i n) (WithSectionUniverse.restriction α M i
            (generator (α.app U).hom (M.obj U) m))
      rw [WithSectionUniverse.restriction_generator])

/-- The canonical balancing-generator formula for the insertion comparison. -/
@[simp]
theorem presheafUnitIso_hom_tmul (U : Cᵒᵖ) (n : N.obj U) (m : M.obj U) :
    (presheafUnitIso α N M).hom.app U
        (tmul (R.obj U) (((restrictRightPresheaf α).obj N).obj U) (M.obj U) n m) =
      tmul (S.obj U) (N.obj U) (moduleObj (α.app U).hom (M.obj U)) n
        (generator (α.app U).hom (M.obj U) m) := rfl

/-- Its inverse multiplies the extended coefficient into the right factor. -/
@[simp]
theorem presheafUnitIso_inv_generator (U : Cᵒᵖ) (n : N.obj U) (m : M.obj U) :
    (presheafUnitIso α N M).inv.app U
      (tmul (S.obj U) (N.obj U) (moduleObj (α.app U).hom (M.obj U)) n
        (generator (α.app U).hom (M.obj U) m)) =
        tmul (R.obj U) (((restrictRightPresheaf α).obj N).obj U) (M.obj U) n m :=
  moduleHom_generator (α.app U).hom (N.obj U) (M.obj U) n m

/-- The specified comparison is natural in both factors. -/
theorem presheafUnitIso_naturality
    {N N' : RightPresheaf.{u, v, w, max w z} S}
    {M M' : PresheafOfModules.{max w z} R} (f : N ⟶ N') (g : M ⟶ M') :
    presheafMap R ((restrictRightPresheaf α).map f) g ≫
        (presheafUnitIso α N' M').hom =
      (presheafUnitIso α N M).hom ≫
        presheafMap S f ((WithSectionUniverse.functor α).map g) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro n m
  change tmul (S.obj U) (N'.obj U) (moduleObj (α.app U).hom (M'.obj U))
      (f.app U n) (generator (α.app U).hom (M'.obj U) (g.app U m)) =
    tmul (S.obj U) (N'.obj U) (moduleObj (α.app U).hom (M'.obj U))
      (f.app U n) ((moduleFunctor (α.app U).hom).map (g.app U)
        (generator (α.app U).hom (M.obj U) m))
  rw [moduleFunctor_map_generator]

end Presheaves

section Sheaves

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)

/-- The actual coefficient map on right modules is the opposite of the given ring-sheaf map. -/
def oppositeSheafMap : oppositeSheaf R ⟶ oppositeSheaf S :=
  ⟨oppositeMap α.hom⟩

/-- Right restriction is ordinary restriction over opposite sheaves. -/
abbrev rightRestrictScalars : RightModule.{u, v, w, z} S ⥤
    RightModule.{u, v, w, z} R :=
  SheafOfModules.restrictScalars (oppositeSheafMap α)

variable [HasSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
  [(SheafOfModules.restrictScalars.{max w z} α).IsRightAdjoint]

/-- Scalar extension and right restriction satisfy the relative tensor associativity formula.
The comparison is sheafification of the explicit generator map, followed by the proved
sheafification comparison and the uniqueness comparison of the displayed adjunctions. -/
def sheafUnitIso (N : RightModule.{u, v, w, max w z} S)
    (M : LeftModule.{u, v, w, max w z} R) :
    sheaf R ((rightRestrictScalars α).obj N) M ≅
      sheaf S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) :=
  (presheafToSheaf J AddCommGrpCat.{max w z}).mapIso
      (presheafUnitIso α.hom N.val M.val) ≪≫
    (letI := relativeTensorSheafificationRightMap_isIso S N.val
      ((WithSectionUniverse.functor α.hom).obj M.val)
     asIso (relativeTensorSheafificationRightMap S N.val
       ((WithSectionUniverse.functor α.hom).obj M.val))) ≪≫
    (tensorLeft S N).mapIso ((SheafOfModules.ChangeOfRings.General.comparison α).app M)

/-- On local balanced generators the sheaf comparison inserts the original adjunction unit. -/
theorem sheafUnitIso_hom_tmul (N : RightModule.{u, v, w, max w z} S)
    (M : LeftModule.{u, v, w, max w z} R) (U : Cᵒᵖ)
    (n : N.val.obj U) (m : M.val.obj U) :
    (sheafUnitIso α N M).hom.hom.app U
        (sheafTmul R ((rightRestrictScalars α).obj N) M U n m) =
      sheafTmul S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) U n
        (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction α).unit.app M).val.app U m) := by
  let T := presheafToSheaf J AddCommGrpCat.{max w z}
  let P := (WithSectionUniverse.functor α.hom).obj M.val
  let e := SheafOfModules.ChangeOfRings.General.comparison.{u, v, w, z} α
  let j := (presheafUnitIso α.hom N.val M.val).hom ≫
    presheafMap S.obj (𝟙 N.val) (sheafificationUnit S P) ≫
      presheafMap S.obj (𝟙 N.val) (e.hom.app M).val
  have he : (sheafUnitIso α N M).hom = T.map j := by
    change (T.map _ ≫ T.map _) ≫ T.map _ = T.map (_ ≫ _ ≫ _)
    simp only [Functor.map_comp, Category.assoc] <;> rfl
  have hu := congrArg
    (fun f : M ⟶ (SheafOfModules.restrictScalars α).obj
      ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) ↦ f.val.app U m)
      (SheafOfModules.ChangeOfRings.General.comparison_unit α M)
  change (e.hom.app M).val.app U
      (((SheafOfModules.ChangeOfRings.General.adjunction α).unit.app M).val.app U m) = _ at hu
  rw [SheafOfModules.ChangeOfRings.General.adjunction_unit_app_generator] at hu
  rw [he]
  have hj := (sheafificationAdjunction J AddCommGrpCat.{max w z}).unit.naturality j
  have hx := (ConcreteCategory.congr_hom (congr_app hj U)
    (tmul (R.obj.obj U) (((rightRestrictScalars α).obj N).val.obj U) (M.val.obj U) n m)).symm
  change (T.map j).hom.app U
      (sheafTmul R ((rightRestrictScalars α).obj N) M U n m) =
    sheafTmul S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) U n
      ((e.hom.app M).val.app U
        ((sheafificationUnit S P).app U (generator (α.hom.app U).hom (M.val.obj U) m))) at hx
  exact hx.trans (congrArg
    (sheafTmul S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) U n) hu)

/-- Naturality of the sheafification step, simultaneously in both tensor factors. -/
theorem sheafificationRight_naturality
    {N N' : RightModule.{u, v, w, max w z} S}
    {P P' : PresheafOfModules.{max w z} S.obj} (f : N ⟶ N') (g : P ⟶ P') :
    (presheafToSheaf J AddCommGrpCat.{max w z}).map
        (presheafMap S.obj f.val g) ≫
      relativeTensorSheafificationRightMap S N'.val P' =
    relativeTensorSheafificationRightMap S N.val P ≫
      (bifunctor S).map
        (X := (N, (PresheafOfModules.sheafification (𝟙 S.obj)).obj P))
        (Y := (N', (PresheafOfModules.sheafification (𝟙 S.obj)).obj P'))
        (f, (PresheafOfModules.sheafification (𝟙 S.obj)).map g) := by
  change (presheafToSheaf J AddCommGrpCat).map _ ≫
      (presheafToSheaf J AddCommGrpCat).map _ =
    (presheafToSheaf J AddCommGrpCat).map _ ≫
      (presheafToSheaf J AddCommGrpCat).map _
  simp only [← Functor.map_comp, ← presheafMap_comp, Category.comp_id, Category.id_comp]
  rw [sheafificationUnit_naturality]

/-- The relative associativity comparison is natural in the actual right and left sheaf maps. -/
theorem sheafUnitIso_naturality
    {N N' : RightModule.{u, v, w, max w z} S}
    {M M' : LeftModule.{u, v, w, max w z} R} (f : N ⟶ N') (g : M ⟶ M') :
    (bifunctor R).map (X := ((rightRestrictScalars α).obj N, M))
        (Y := ((rightRestrictScalars α).obj N', M')) ((rightRestrictScalars α).map f, g) ≫
        (sheafUnitIso α N' M').hom =
      (sheafUnitIso α N M).hom ≫
        (bifunctor S).map (X := (N, (SheafOfModules.ChangeOfRings.extendScalars α).obj M))
          (Y := (N', (SheafOfModules.ChangeOfRings.extendScalars α).obj M'))
          (f, (SheafOfModules.ChangeOfRings.extendScalars α).map g) := by
  apply (homEquiv R ((rightRestrictScalars α).obj N) M
    (sheaf S N' ((SheafOfModules.ChangeOfRings.extendScalars α).obj M'))).injective
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intro n m
  change (sheafUnitIso α N' M').hom.hom.app U
      (((bifunctor R).map (X := ((rightRestrictScalars α).obj N, M))
        (Y := ((rightRestrictScalars α).obj N', M'))
        ((rightRestrictScalars α).map f, g)).hom.app U
          (sheafTmul R ((rightRestrictScalars α).obj N) M U n m)) =
    ((bifunctor S).map (X := (N, (SheafOfModules.ChangeOfRings.extendScalars α).obj M))
      (Y := (N', (SheafOfModules.ChangeOfRings.extendScalars α).obj M'))
      (f, (SheafOfModules.ChangeOfRings.extendScalars α).map g)).hom.app U
        ((sheafUnitIso α N M).hom.hom.app U
          (sheafTmul R ((rightRestrictScalars α).obj N) M U n m))
  rw [sheafTmul_map, sheafUnitIso_hom_tmul, sheafUnitIso_hom_tmul, sheafTmul_map]
  apply congrArg (sheafTmul S N'
    ((SheafOfModules.ChangeOfRings.extendScalars α).obj M') U (f.val.app U n))
  exact congrArg
    (fun h : M ⟶ (SheafOfModules.restrictScalars α).obj
      ((SheafOfModules.ChangeOfRings.extendScalars α).obj M') ↦ h.val.app U m)
    ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction α).unit.naturality g)

/-- Naturality in the curried coordinates used by the actual tensor bicomplex.
This avoids unfolding either balancing quotient when passing to complexes. -/
theorem sheafUnitIso_curried_naturality
    {N N' : RightModule.{u, v, w, max w z} S}
    {M M' : LeftModule.{u, v, w, max w z} R} (f : N ⟶ N') (g : M ⟶ M') :
    (((CategoryTheory.Functor.curry.obj (bifunctor R)).map
        ((rightRestrictScalars α).map f)).app M ≫
      ((CategoryTheory.Functor.curry.obj (bifunctor R)).obj
        ((rightRestrictScalars α).obj N')).map g) ≫
        (sheafUnitIso α N' M').hom =
      (sheafUnitIso α N M).hom ≫
        (((CategoryTheory.Functor.curry.obj (bifunctor S)).map f).app
            ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) ≫
          ((CategoryTheory.Functor.curry.obj (bifunctor S)).obj N').map
            ((SheafOfModules.ChangeOfRings.extendScalars α).map g)) := by
  simp only [CategoryTheory.Functor.curry_obj_map_app,
    CategoryTheory.Functor.curry_obj_obj_map]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  simpa using sheafUnitIso_naturality α f g

end Sheaves

end ScalarExtension

end SheafOfModules.RingedSite.Tensor.Relative

