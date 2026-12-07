module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Coherent formal module systems on schemes

This file defines coherent inverse systems of module sheaves along ideal-sheaf data and bundles
them as a full subcategory.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- An inverse system of coherent modules is a coherent formal module system along `I` when each
affine stage is annihilated by the corresponding power of `I` and each successor map induces the
expected quotient bijection. -/
def IsCoherentFormalModuleSystem {X : Scheme.{u}} (I : X.IdealSheafData) :
    ObjectProperty (SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)) :=
  fun F ↦
    (∀ n : ℕ, ∀ U : X.affineOpens,
      I.ideal U ^ n •
          (⊤ : Submodule Γ(X, U.1) ((F.obj (op n)).obj.val.obj (op U.1))) = ⊥) ∧
    ∀ n : ℕ, ∀ U : X.affineOpens,
      ∃ hquot :
          I.ideal U ^ n •
              (⊤ : Submodule Γ(X, U.1)
                ((F.obj (op (n + 1))).obj.val.obj (op U.1))) ≤
            (((F.stepMap n).hom.val.app (op U.1)).hom).ker,
        Function.Bijective
          (Submodule.liftQ
            (I.ideal U ^ n •
              (⊤ : Submodule Γ(X, U.1)
                ((F.obj (op (n + 1))).obj.val.obj (op U.1))))
            (((F.stepMap n).hom.val.app (op U.1)).hom)
            hquot)

/-- The full category of coherent formal module systems along ideal-sheaf data `I`. -/
abbrev CoherentFormalModules (X : Scheme.{u}) (I : X.IdealSheafData) :=
  (IsCoherentFormalModuleSystem I).FullSubcategory

/-- An inverse system is a coherent formal module system exactly when its affine stages satisfy
the annihilation and successor-quotient conditions. -/
theorem isCoherentFormalModuleSystem_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (F : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)) :
    IsCoherentFormalModuleSystem I F ↔
      (∀ n : ℕ, ∀ U : X.affineOpens,
        I.ideal U ^ n •
            (⊤ : Submodule Γ(X, U.1) ((F.obj (op n)).obj.val.obj (op U.1))) = ⊥) ∧
      ∀ n : ℕ, ∀ U : X.affineOpens,
        ∃ hquot :
            I.ideal U ^ n •
                (⊤ : Submodule Γ(X, U.1)
                  ((F.obj (op (n + 1))).obj.val.obj (op U.1))) ≤
              (((F.stepMap n).hom.val.app (op U.1)).hom).ker,
          Function.Bijective
            (Submodule.liftQ
              (I.ideal U ^ n •
                (⊤ : Submodule Γ(X, U.1)
                  ((F.obj (op (n + 1))).obj.val.obj (op U.1))))
              (((F.stepMap n).hom.val.app (op U.1)).hom)
              hquot) := Iff.rfl

/-- The zero inverse system is a coherent formal module system over a Noetherian scheme. -/
instance isCoherentFormalModuleSystem_containsZero {X : Scheme.{u}} [IsNoetherian X]
    (I : X.IdealSheafData) : (IsCoherentFormalModuleSystem I).ContainsZero := by
  let Z₀ : RingedSpace.Coh X.toRingedSpace :=
    ⟨0, (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).prop_zero⟩
  let Z : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace) :=
    (Functor.const _).obj Z₀
  have hZ₀ : IsZero Z₀ := IsZero.of_full_of_faithful_of_isZero
    (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι Z₀ (isZero_zero _)
  have hZ (n : ℕ) (U : X.affineOpens) :
      Subsingleton ((Z.obj (op n)).obj.val.obj (op U.1)) := by
    apply ModuleCat.subsingleton_of_isZero
    exact (SheafOfModules.evaluation X.toRingedSpace.ringCatSheaf (op U.1)).map_isZero
      (isZero_zero _)
  refine ⟨⟨Z, Functor.isZero Z (fun _ ↦ hZ₀), ?_, ?_⟩⟩
  · intro n U
    letI := hZ n U
    exact Subsingleton.elim _ _
  · intro n U
    letI := hZ n U
    letI := hZ (n + 1) U
    refine ⟨?_, ?_⟩
    · intro x _
      exact Subsingleton.elim _ _
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The affine quotient conditions are stable under a split sum decomposition. -/
theorem isCoherentFormalModuleSystem_of_split {X : Scheme.{u}} (I : X.IdealSheafData)
    {F G H : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)}
    (p : H ⟶ F) (q : H ⟶ G) (i : F ⟶ H) (j : G ⟶ H)
    (ht : p ≫ i + q ≫ j = 𝟙 H)
    (hF : IsCoherentFormalModuleSystem I F) (hG : IsCoherentFormalModuleSystem I G) :
    IsCoherentFormalModuleSystem I H := by
  let E (n : ℕ) (U : X.affineOpens) :
      SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace) ⥤ ModuleCat Γ(X, U.1) :=
    (CategoryTheory.evaluation ℕᵒᵖ (RingedSpace.Coh X.toRingedSpace)).obj (op n) ⋙
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι ⋙
        SheafOfModules.evaluation X.toRingedSpace.ringCatSheaf (op U.1)
  have total (n : ℕ) (U : X.affineOpens) (x : (E n U).obj H) :
      (E n U).map i ((E n U).map p x) +
        (E n U).map j ((E n U).map q x) = x := by
    exact congrArg (fun f : H ⟶ H ↦ ((f.app (op n)).hom.val.app (op U.1)).hom x) ht
  have mapIdeal (U : X.affineOpens) {M N : ModuleCat Γ(X, U.1)}
      (a : M ⟶ N) (K : Ideal Γ(X, U.1)) {x : M}
      (hx : x ∈ K • (⊤ : Submodule Γ(X, U.1) M)) :
      a x ∈ K • (⊤ : Submodule Γ(X, U.1) N) := by
    exact Submodule.smul_induction_on hx (fun r hr y _ ↦ by
      rw (config := { transparency := .all }) [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top) (fun x y hx hy ↦ by
      rw (config := { transparency := .all }) [map_add]
      exact Submodule.add_mem _ hx hy)
  have natural {A B : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)}
      (a : A ⟶ B) (n : ℕ) (U : X.affineOpens) (x : (E (n + 1) U).obj A) :
      (E n U).map a ((A.stepMap n).hom.val.app (op U.1) x) =
        (B.stepMap n).hom.val.app (op U.1) ((E (n + 1) U).map a x) := by
    exact congrArg (fun f ↦ f.hom.val.app (op U.1) x)
      (a.naturality (homOfLE (Nat.le_add_right n 1)).op)
  have ker_mem {A : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)}
      (hA : IsCoherentFormalModuleSystem I A) (n : ℕ) (U : X.affineOpens)
      (x : (E (n + 1) U).obj A) (hx : (A.stepMap n).hom.val.app (op U.1) x = 0) :
      x ∈ I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) ((E (n + 1) U).obj A)) := by
    obtain ⟨h, hb⟩ := hA.2 n U
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hb.injective
    rw (config := { transparency := .all }) [Submodule.liftQ_apply, map_zero]
    exact hx
  have surj {A : SequentialInverseSystem (RingedSpace.Coh X.toRingedSpace)}
      (hA : IsCoherentFormalModuleSystem I A) (n : ℕ) (U : X.affineOpens) :
      Function.Surjective ((A.stepMap n).hom.val.app (op U.1)) := by
    obtain ⟨h, hb⟩ := hA.2 n U
    intro y
    obtain ⟨z, hz⟩ := hb.surjective y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    exact ⟨x, hz⟩
  have annihilated (n : ℕ) (U : X.affineOpens) :
      I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) ((E n U).obj H)) = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hp := mapIdeal U ((E n U).map p) (I.ideal U ^ n) hx
    have hq := mapIdeal U ((E n U).map q) (I.ideal U ^ n) hx
    rw (config := { transparency := .all }) [hF.1 n U] at hp
    rw (config := { transparency := .all }) [hG.1 n U] at hq
    change (E n U).map p x = 0 at hp
    change (E n U).map q x = 0 at hq
    change x = 0
    rw (config := { transparency := .all }) [← total n U x, hp, hq, map_zero, map_zero, zero_add]
  refine ⟨annihilated, ?_⟩
  intro n U
  have hk : I.ideal U ^ n •
      (⊤ : Submodule Γ(X, U.1) ((E (n + 1) U).obj H)) ≤
      ((H.stepMap n).hom.val.app (op U.1)).hom.ker := by
    intro x hx
    have hm := mapIdeal U ((H.stepMap n).hom.val.app (op U.1)) (I.ideal U ^ n) hx
    rw (config := { transparency := .all }) [annihilated n U] at hm
    exact hm
  refine ⟨hk, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply Submodule.ker_liftQ_eq_bot
    intro x hx
    have hp : (F.stepMap n).hom.val.app (op U.1) ((E (n + 1) U).map p x) = 0 := by
      rw (config := { transparency := .all }) [← natural p n U x]
      change (E n U).map p (((H.stepMap n).hom.val.app (op U.1)).hom x) = 0
      rw (config := { transparency := .all }) [show ((H.stepMap n).hom.val.app (op U.1)).hom x = 0 from hx, map_zero]
    have hq : (G.stepMap n).hom.val.app (op U.1) ((E (n + 1) U).map q x) = 0 := by
      rw (config := { transparency := .all }) [← natural q n U x]
      change (E n U).map q (((H.stepMap n).hom.val.app (op U.1)).hom x) = 0
      rw (config := { transparency := .all }) [show ((H.stepMap n).hom.val.app (op U.1)).hom x = 0 from hx, map_zero]
    rw (config := { transparency := .all }) [← total (n + 1) U x]
    exact Submodule.add_mem _
      (mapIdeal U ((E (n + 1) U).map i) _ (ker_mem hF n U _ hp))
      (mapIdeal U ((E (n + 1) U).map j) _ (ker_mem hG n U _ hq))
  · intro y
    obtain ⟨a, ha⟩ := surj hF n U ((E n U).map p y)
    obtain ⟨b, hb⟩ := surj hG n U ((E n U).map q y)
    refine ⟨Submodule.Quotient.mk ((E (n + 1) U).map i a +
      (E (n + 1) U).map j b), ?_⟩
    change (H.stepMap n).hom.val.app (op U.1)
      ((E (n + 1) U).map i a + (E (n + 1) U).map j b) = y
    rw (config := { transparency := .all }) [map_add, ← natural i n U a, ← natural j n U b, ha, hb]
    exact total n U y

/-- Coherent formal module systems over a Noetherian scheme are closed under cokernels. -/
instance isCoherentFormalModuleSystem_isClosedUnderCokernels {X : Scheme.{u}} [IsNoetherian X]
    (I : X.IdealSheafData) :
    (IsCoherentFormalModuleSystem I).IsClosedUnderCokernels := sorry

/-- Coherent formal module systems over a Noetherian scheme are closed under finite products. -/
instance isCoherentFormalModuleSystem_isClosedUnderFiniteProducts
    {X : Scheme.{u}} [IsNoetherian X] (I : X.IdealSheafData) :
    (IsCoherentFormalModuleSystem I).IsClosedUnderFiniteProducts := by
  let P := IsCoherentFormalModuleSystem I
  letI : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦
    isCoherentFormalModuleSystem_of_split I e.inv 0 e.hom 0 (by simp) h h⟩
  letI : P.IsClosedUnderBinaryProducts := by
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨F, hF⟩
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    have hAB : P (A ⊞ B) :=
      isCoherentFormalModuleSystem_of_split I biprod.fst biprod.snd biprod.inl biprod.inr
        biprod.total (hF ⟨WalkingPair.left⟩) (hF ⟨WalkingPair.right⟩)
    exact P.prop_of_iso ((biprod.isoProd A B) ≪≫
      (HasLimit.isoOfNatIso (diagramIsoPair F)).symm) hAB
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'


namespace CoherentFormalModules

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- The inverse system of module sheaves underlying a coherent formal module. -/
abbrev moduleSystem (F : CoherentFormalModules X I) : SequentialInverseSystem X.Modules :=
  F.obj ⋙ (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι

/-- The inverse limit sheaf underlying a coherent formal module. -/
noncomputable abbrev limitModule (F : CoherentFormalModules X I) : X.Modules :=
  limit (moduleSystem F)

/-- The projection of the inverse limit onto a stage of the formal module. -/
abbrev stageProjection (F : CoherentFormalModules X I) (n : ℕ) :
    limitModule F ⟶ (F.obj.obj (op n)).obj :=
  limit.π (moduleSystem F) (op n)

set_option backward.isDefEq.respectTransparency false in
/-- Taking the inverse limit of the underlying sheaves is functorial. -/
def limitFunctor (I : X.IdealSheafData) : CoherentFormalModules X I ⥤ X.Modules where
  obj := limitModule
  map f := limMap (Functor.whiskerRight f.hom
    (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι)
  map_id := by
    intro F
    apply limit.hom_ext
    intro n
    simp [moduleSystem]
  map_comp := by
    intro F G H f g
    apply limit.hom_ext
    intro n
    simp [moduleSystem, Category.assoc]

/-- The limit projections are natural in the coherent formal module. -/
@[reassoc]
theorem limitFunctor_map_stageProjection {F G : CoherentFormalModules X I}
    (f : F ⟶ G) (n : ℕ) :
    (limitFunctor I).map f ≫ stageProjection G n =
      stageProjection F n ≫ (f.hom.app (op n)).hom := by
  exact limMap_π _ _

set_option backward.isDefEq.respectTransparency false in
/-- Taking inverse limits sends a zero map of formal modules to zero. -/
@[simp]
theorem limitFunctor_map_zero (F G : CoherentFormalModules X I) :
    (limitFunctor I).map (0 : F ⟶ G) = 0 := by
  apply limit.hom_ext
  intro n
  simp [limitFunctor, moduleSystem]

end CoherentFormalModules

end AlgebraicGeometry.Scheme
