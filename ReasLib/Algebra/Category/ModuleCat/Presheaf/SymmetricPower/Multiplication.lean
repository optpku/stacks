module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication of symmetric-power presheaves

The fixed-degree symmetric products on section modules commute with restriction and assemble into
presheaf morphisms
`presheaf 𝒪 F n ⊗ presheaf 𝒪 F m ⟶ presheaf 𝒪 F (n + m)`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- Restriction sends a pure symmetric tensor to the tensor of the restricted entries. -/
private theorem restriction_mk
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) (x : SymmetricPower.UFin n → sectionObj 𝒪 F U) :
    map 𝒪 F n i (ModuleCat.symmetricPower.mk x) =
      ModuleCat.symmetricPower.mk (R := 𝒪.obj V) (M := sectionObj 𝒪 F V)
        (fun j ↦ restriction 𝒪 F i (x j)) := by
  exact ModuleCat.symmetricPower.mapRestrictScalars_mk (𝒪.map i).hom
    (restriction 𝒪 F i) n x

/-- Objectwise symmetric products commute with restriction maps. -/
theorem mulHom_app_naturality
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (PresheafOfModules.Monoidal.tensorObj
        (presheaf 𝒪 F n) (presheaf 𝒪 F m)).map i ≫
        (ModuleCat.restrictScalars (𝒪.map i).hom).map
          (ModuleCat.symmetricPower.mul (sectionObj 𝒪 F V) n m) =
      ModuleCat.symmetricPower.mul (sectionObj 𝒪 F U) n m ≫
        map 𝒪 F (n + m) i := by
  apply ModuleCat.hom_ext (R := 𝒪.obj U)
  change (_ : ((sectionObj 𝒪 F U).symmetricPower n ⊗[𝒪.obj U]
      (sectionObj 𝒪 F U).symmetricPower m) →ₗ[𝒪.obj U]
        (ModuleCat.restrictScalars (𝒪.map i).hom).obj
          ((sectionObj 𝒪 F V).symmetricPower (n + m))) = _
  apply TensorProduct.ext
  apply SymmetricPower.linearMap_ext (R := 𝒪.obj U)
  intro x
  apply SymmetricPower.linearMap_ext (R := 𝒪.obj U)
  intro y
  change ModuleCat.symmetricPower.mul (sectionObj 𝒪 F V) n m
      (map 𝒪 F n i (ModuleCat.symmetricPower.mk x) ⊗ₜ
        map 𝒪 F m i (ModuleCat.symmetricPower.mk y)) =
    map 𝒪 F (n + m) i
      (ModuleCat.symmetricPower.mul (sectionObj 𝒪 F U) n m
        (ModuleCat.symmetricPower.mk x ⊗ₜ ModuleCat.symmetricPower.mk y))
  rw [restriction_mk, restriction_mk, ModuleCat.symmetricPower.mul_tmul_mk,
    ModuleCat.symmetricPower.mul_tmul_mk, restriction_mk]
  congr 1
  funext j
  dsimp only [ModuleCat.symmetricPower.append, Function.comp_apply]
  cases (ModuleCat.symmetricPower.sumUFinEquiv n m).symm j <;> rfl

/-- The multiplication morphism
`presheaf 𝒪 F n ⊗ presheaf 𝒪 F m ⟶ presheaf 𝒪 F (n + m)` for a module presheaf. -/
@[stacks 01CF "multiplication of symmetric-power presheaves"]
noncomputable def mulHom
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m : ℕ) :
    PresheafOfModules.Monoidal.tensorObj
        (presheaf 𝒪 F n) (presheaf 𝒪 F m) ⟶
      presheaf 𝒪 F (n + m) where
  app U := ModuleCat.symmetricPower.mul (sectionObj 𝒪 F U) n m
  naturality := mulHom_app_naturality 𝒪 F n m

/-- A component of symmetric-power presheaf multiplication is the corresponding
`ModuleCat` multiplication. -/
theorem mulHom_app
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m : ℕ) (U : Cᵒᵖ) :
    (mulHom 𝒪 F n m).app U =
      ModuleCat.symmetricPower.mul (sectionObj 𝒪 F U) n m := by
  rfl

/-- Presheaf symmetric multiplication concatenates pure symmetric tensors sectionwise. -/
@[simp]
theorem mulHom_app_tmul_mk
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m : ℕ) (U : Cᵒᵖ)
    (x : SymmetricPower.UFin n → sectionObj 𝒪 F U)
    (y : SymmetricPower.UFin m → sectionObj 𝒪 F U) :
    (mulHom 𝒪 F n m).app U
        (ModuleCat.symmetricPower.mk x ⊗ₜ ModuleCat.symmetricPower.mk y) =
      ModuleCat.symmetricPower.mk (ModuleCat.symmetricPower.append x y) := by
  exact ModuleCat.symmetricPower.mul_tmul_mk (sectionObj 𝒪 F U) n m x y

/-- Symmetric-power presheaf multiplication is natural in the module presheaf. -/
theorem mulHom_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (n m : ℕ) :
    PresheafOfModules.Monoidal.tensorHom (hom 𝒪 f n) (hom 𝒪 f m) ≫
        mulHom 𝒪 G n m =
      mulHom 𝒪 F n m ≫ hom 𝒪 f (n + m) := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.symmetricPower.mul_naturality (homApp 𝒪 f U) n m

/-- Objectwise degree-zero symmetric units commute with restriction maps. -/
theorem oneHom_app_naturality
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (PresheafOfModules.unit (RingPresheaf 𝒪)).map i ≫
        (ModuleCat.restrictScalars (𝒪.map i).hom).map
          (ModuleCat.symmetricPower.one (sectionObj 𝒪 F V)) =
      ModuleCat.symmetricPower.one (sectionObj 𝒪 F U) ≫ map 𝒪 F 0 i := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ModuleCat.symmetricPower.one (sectionObj 𝒪 F V) ((𝒪.map i).hom 1) =
    map 𝒪 F 0 i (ModuleCat.symmetricPower.one (sectionObj 𝒪 F U) 1)
  rw [map_one, ModuleCat.symmetricPower.one_apply_one,
    ModuleCat.symmetricPower.one_apply_one, restriction_mk]
  congr 1
  exact funext fun j ↦ Fin.elim0 j.down

/-- The degree-zero unit morphism from the tensor-unit presheaf to `presheaf 𝒪 F 0`. -/
@[stacks 01CF "degree-zero unit of symmetric-power presheaves"]
noncomputable def oneHom
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) :
    𝟙_ (PresheafOfModules.{w} (RingPresheaf 𝒪)) ⟶ presheaf 𝒪 F 0 where
  app U := ModuleCat.symmetricPower.one (sectionObj 𝒪 F U)
  naturality := oneHom_app_naturality 𝒪 F

/-- A component of the degree-zero unit is the corresponding `ModuleCat` unit. -/
theorem oneHom_app
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    (oneHom 𝒪 F).app U =
      ModuleCat.symmetricPower.one (sectionObj 𝒪 F U) := by
  rfl

/-- The degree-zero unit sends the section-ring unit to the empty pure symmetric tensor. -/
@[simp]
theorem oneHom_app_one
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    (oneHom 𝒪 F).app U (1 : 𝒪.obj U) =
      ModuleCat.symmetricPower.mk (R := 𝒪.obj U) (M := sectionObj 𝒪 F U)
        (fun i : SymmetricPower.UFin 0 ↦ Fin.elim0 i.down) := by
  exact ModuleCat.symmetricPower.one_apply_one (sectionObj 𝒪 F U)

/-- The degree-zero symmetric unit is natural in the module presheaf. -/
theorem oneHom_naturality
    {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)} (f : F ⟶ G) :
    oneHom 𝒪 F ≫ hom 𝒪 f 0 = oneHom 𝒪 G := by
  apply PresheafOfModules.hom_ext
  intro U
  exact ModuleCat.symmetricPower.one_naturality (homApp 𝒪 f U)

/-- Degree reindexing evaluates to the corresponding reindexing of section modules. -/
private theorem degree_eqToHom_app
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) {n m : ℕ} (h : n = m) (U : Cᵒᵖ) :
    (eqToHom (congrArg (presheaf 𝒪 F) h)).app U =
      eqToHom (congrArg (fun d ↦ (sectionObj 𝒪 F U).symmetricPower d) h) := by
  subst m
  rfl

/-- Symmetric-power presheaf multiplication is associative, with degree reindexing explicit. -/
theorem mulHom_assoc
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m k : ℕ) :
    (α_ (presheaf 𝒪 F n) (presheaf 𝒪 F m) (presheaf 𝒪 F k)).hom ≫
        (presheaf 𝒪 F n ◁ mulHom 𝒪 F m k) ≫ mulHom 𝒪 F n (m + k) =
      (mulHom 𝒪 F n m ▷ presheaf 𝒪 F k) ≫ mulHom 𝒪 F (n + m) k ≫
        eqToHom (congrArg (presheaf 𝒪 F) (Nat.add_assoc n m k)) := by
  apply PresheafOfModules.hom_ext
  intro U
  simp only [PresheafOfModules.comp_app]
  erw [degree_eqToHom_app 𝒪 F (Nat.add_assoc n m k) U]
  exact ModuleCat.symmetricPower.mul_assoc (sectionObj 𝒪 F U) n m k

/-- The degree-zero symmetric presheaf is a left unit. -/
theorem oneHom_mul
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) :
    (λ_ (presheaf 𝒪 F n)).hom =
      (oneHom 𝒪 F ▷ presheaf 𝒪 F n) ≫ mulHom 𝒪 F 0 n ≫
        eqToHom (congrArg (presheaf 𝒪 F) (Nat.zero_add n)) := by
  apply PresheafOfModules.hom_ext
  intro U
  simp only [PresheafOfModules.comp_app]
  erw [degree_eqToHom_app 𝒪 F (Nat.zero_add n) U]
  exact ModuleCat.symmetricPower.one_mul (sectionObj 𝒪 F U) n

/-- The degree-zero symmetric presheaf is a right unit. -/
theorem mulHom_one
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) :
    (ρ_ (presheaf 𝒪 F n)).hom =
      (presheaf 𝒪 F n ◁ oneHom 𝒪 F) ≫ mulHom 𝒪 F n 0 ≫
        eqToHom (congrArg (presheaf 𝒪 F) (Nat.add_zero n)) := by
  apply PresheafOfModules.hom_ext
  intro U
  simp only [PresheafOfModules.comp_app]
  erw [degree_eqToHom_app 𝒪 F (Nat.add_zero n) U]
  exact ModuleCat.symmetricPower.mul_one (sectionObj 𝒪 F U) n

/-- Symmetric-power presheaf multiplication commutes with the symmetric braiding. -/
theorem mulHom_braiding
    (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n m : ℕ) :
    (β_ (presheaf 𝒪 F n) (presheaf 𝒪 F m)).hom ≫ mulHom 𝒪 F m n =
      mulHom 𝒪 F n m ≫
        eqToHom (congrArg (presheaf 𝒪 F) (Nat.add_comm n m)) := by
  apply PresheafOfModules.hom_ext
  intro U
  simp only [PresheafOfModules.comp_app]
  erw [degree_eqToHom_app 𝒪 F (Nat.add_comm n m) U]
  exact ModuleCat.symmetricPower.mul_braiding (sectionObj 𝒪 F U) n m

end PresheafOfModules.SymmetricPower
