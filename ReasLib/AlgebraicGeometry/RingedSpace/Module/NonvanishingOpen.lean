module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NonvanishingLocus

/-!
# Nonvanishing Opens of Sections of Invertible Module Sheaves

This file upgrades the stalkwise nonvanishing locus of a section to its canonical open subset
and records the induced trivialization over that open.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open TopologicalSpace
open SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u})

/-- The morphism from the structure module induced by restricting a global section to `U`. -/
@[stacks 01CY "restricted section morphism"]
noncomputable abbrev sectionOverHom (ℒ : X.Modules) (s : ℒ.sections) (U : Opens X) :
    SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ ℒ.over U :=
  (ℒ.over U).unitHomEquiv.symm
    (SheafOfModules.pushforwardSections (𝟙 (X.ringCatSheaf.over U)) s)

/-- On every object of the slice, the section morphism multiplies by the given section. -/
@[simp]
theorem sectionOverHom_app (ℒ : X.Modules) (s : ℒ.sections) (U : Opens X)
    (V : Over U) (r : X.ringCatSheaf.obj.obj (op V.left)) :
    (sectionOverHom X ℒ s U).val.app (op V) r = (@SMul.smul _ (ℒ.val.obj (op V.left))
      (inferInstanceAs (SMul (X.ringCatSheaf.obj.obj (op V.left))
        (ℒ.val.obj (op V.left)))) r (s.1 (op V.left))) := by
  rfl

/-- Restricting the section morphism to a smaller slice has the same components as
constructing the section morphism on that slice. -/
theorem sectionOverHom_app_restrict (ℒ : X.Modules) (s : ℒ.sections)
    {U V : Opens X} (i : V ⟶ U) (W : Over V)
    (r : X.ringCatSheaf.obj.obj (op W.left)) :
    (sectionOverHom X ℒ s U).val.app (op (Over.mk (W.hom ≫ i))) r =
      (sectionOverHom X ℒ s V).val.app (op W) r := by
  rw [sectionOverHom_app, sectionOverHom_app]
  rfl

/-- The slice section morphism is the restriction of the actual global section morphism. -/
theorem sectionOverHom_eq_over (ℒ : X.Modules) (s : ℒ.sections) (U : Opens X) :
    sectionOverHom X ℒ s U = (ℒ.unitHomEquiv.symm s).over U := by
  ext V
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On additive stalks the global section morphism is multiplication by its germ, after
identifying the unit-module stalk with the ring stalk by the canonical additive comparison. -/
theorem sectionHom_stalk_apply (ℒ : X.Modules) (s : ℒ.sections) (x : X)
    (m : TopCat.Presheaf.stalk (X := X.carrier) (C := AddCommGrpCat.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map
        (ℒ.unitHomEquiv.symm s).val)) m =
      (@SMul.smul (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℒ.val.presheaf x)
        (inferInstanceAs (SMul (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℒ.val.presheaf x))))
        ((SheafOfModules.unitStalkAddIso X.sheaf x).hom m)
        (TopCat.Presheaf.Γgerm ℒ.val.presheaf x (s.1 (op ⊤))) := by
  obtain ⟨U, hx, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (SheafOfModules.unit X.ringCatSheaf).val.presheaf m
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change TopCat.Presheaf.germ ℒ.val.presheaf U x hx
    ((@SMul.smul (X.presheaf.obj (op U)) (ℒ.val.obj (op U))
      (inferInstanceAs (SMul (X.presheaf.obj (op U)) (ℒ.val.obj (op U)))))
      r (s.1 (op U))) = _
  erw [PresheafOfModules.germ_smul, unitStalkAddIso_germ]
  congr 1
  have hs := s.2 (homOfLE (show U ≤ ⊤ from le_top)).op
  change ℒ.val.map (homOfLE (show U ≤ ⊤ from le_top)).op (s.1 (op ⊤)) = s.1 (op U) at hs
  rw [← hs]
  exact TopCat.Presheaf.Γgerm_res_apply ℒ.val.presheaf x hx _

/-- Stalkwise bijectivity of multiplication by a section suffices for its actual slice
morphism to be invertible. This statement applies to arbitrary module sheaves and opens. -/
theorem isIso_sectionOverHom_of_stalk_smul_bijective
    (ℒ : X.Modules) (s : ℒ.sections) (U : Opens X)
    (h : ∀ x ∈ U, Function.Bijective (fun r : X.presheaf.stalk x ↦
      r • TopCat.Presheaf.Γgerm ℒ.val.presheaf x (s.1 (op ⊤)))) :
    IsIso (sectionOverHom X ℒ s U) := by
  rw [sectionOverHom_eq_over]
  apply isIso_moduleOver_of_stalk_bijective
  intro x hx
  have hb := (h x hx).comp (ConcreteCategory.bijective_of_isIso
    (SheafOfModules.unitStalkAddIso X.sheaf x).hom)
  have heq := funext (sectionHom_stalk_apply X ℒ s x)
  rw [heq]
  exact hb

namespace SectionNonvanishing

/-- In a specified rank-one coordinate, membership in `I M` is membership of the
coefficient in `I`. This lemma requires no local-ring hypothesis. -/
theorem mem_ideal_smul_top_iff
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (I : Ideal R) (m : M) :
    m ∈ I • (⊤ : Submodule R M) ↔ e m ∈ I := by
  constructor
  · intro hm
    refine Submodule.smul_induction_on (p := fun n ↦ e n ∈ I) hm ?_ ?_
    · intro r hr n _
      rw [map_smul, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · intro x y hx hy
      rw [map_add]
      exact I.add_mem hx hy
  · intro hm
    have h := Submodule.smul_mem_smul hm
      (show e.symm 1 ∈ (⊤ : Submodule R M) from Submodule.mem_top)
    have heq : e m • e.symm 1 = m := by
      apply e.injective
      simp only [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    rwa [heq] at h

/-- A nonvanishing element of a rank-one module over a local ring has unit coefficient
in every specified rank-one coordinate. -/
theorem nonvanishing_iff_isUnit_coordinate
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (m : M) :
    m ∉ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) ↔ IsUnit (e m) := by
  rw [mem_ideal_smul_top_iff e, IsLocalRing.notMem_maximalIdeal]

/-- The scalar-multiplication map of a nonvanishing element of a rank-one module is
bijective. The coordinate is used only in this proof, and no inverse is selected from an
unproved existence statement. -/
theorem bijective_smul_of_nonvanishing
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (m : M)
    (hm : m ∉ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M)) :
    Function.Bijective (fun r : R ↦ r • m) := by
  obtain ⟨a, ha⟩ := (nonvanishing_iff_isUnit_coordinate e m).mp hm
  constructor
  · intro r t h
    have h' := congrArg (fun z : M ↦ e z * (↑a⁻¹ : R)) h
    simpa [map_smul, smul_eq_mul, ← ha, mul_assoc] using h'
  · intro n
    refine ⟨e n * (↑a⁻¹ : R), ?_⟩
    apply e.injective
    simp [map_smul, smul_eq_mul, ← ha, mul_assoc]

/-- Over a local ring, an explicit tensor inverse gives a genuine rank-one linear
coordinate. This is a pure algebra statement: it does not select a stalk comparison or
any other geometric data. -/
theorem linearEquiv_of_local_tensorInverse
    {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : TensorProduct R M N ≃ₗ[R] R) :
    Nonempty (M ≃ₗ[R] R) := by
  letI : Module.Invertible R M := Module.Invertible.left e
  letI : Module.Flat R M := Module.Flat.of_projective
  letI : Module.Free R M := Module.free_of_flat_of_isLocalRing
  exact Module.Invertible.free_iff_linearEquiv.mp inferInstance

/-- In the same explicit local tensor-inverse setting, a section outside the maximal-ideal
multiple of `M` acts by a bijective scalar-multiplication map. -/
theorem bijective_smul_of_local_tensorInverse
    {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : TensorProduct R M N ≃ₗ[R] R) (m : M)
    (hm : m ∉ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M)) :
    Function.Bijective (fun r : R ↦ r • m) := by
  obtain ⟨coordinate⟩ := linearEquiv_of_local_tensorInverse e
  exact bijective_smul_of_nonvanishing coordinate m hm

/-- A nonvanishing vector admits a dual vector pairing to one. -/
theorem exists_pairing_eq_one
    {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : TensorProduct R M N ≃ₗ[R] R) (m : M)
    (hm : m ∉ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M)) :
    ∃ n : N, e (m ⊗ₜ[R] n) = 1 := by
  have hs := (bijective_smul_of_local_tensorInverse e m hm).surjective
  have h : ∀ z : TensorProduct R M N, ∃ n : N, m ⊗ₜ[R] n = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      obtain ⟨r, rfl⟩ := hs a
      exact ⟨r • b, (TensorProduct.tmul_smul r m b).trans
        (TensorProduct.smul_tmul' r m b)⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', TensorProduct.tmul_add _ _ _⟩
  obtain ⟨n, hn⟩ := h (e.symm 1)
  exact ⟨n, by rw [hn, e.apply_symm_apply]⟩

/-- Pairing to one prevents membership in the maximal-ideal multiple. -/
theorem nonvanishing_of_pairing_eq_one
    {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : TensorProduct R M N ≃ₗ[R] R) (m : M) (n : N)
    (h : e (m ⊗ₜ[R] n) = 1) :
    m ∉ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) := by
  intro hm
  have hi : e (m ⊗ₜ[R] n) ∈ IsLocalRing.maximalIdeal R := by
    refine Submodule.smul_induction_on
      (p := fun a ↦ e (a ⊗ₜ[R] n) ∈ IsLocalRing.maximalIdeal R) hm ?_ ?_
    · intro r hr a _
      rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
      exact (IsLocalRing.maximalIdeal R).mul_mem_right _ hr
    · intro a b ha hb
      rw [TensorProduct.add_tmul, map_add]
      exact (IsLocalRing.maximalIdeal R).add_mem ha hb
  rw [h] at hi
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem (IsLocalRing.maximalIdeal R) hi isUnit_one)

/-- Naturality of the additive germ, proved directly for the specified stalk map. -/
theorem stalkMap_germ (x : X) {F G : X.Modules} (f : F ⟶ G)
    (U : Opens X) (hx : x ∈ U) (m : F.val.obj (op U)) :
    moduleStalkMap x f (TopCat.Presheaf.germ F.val.presheaf U x hx m) =
      TopCat.Presheaf.germ G.val.presheaf U x hx (f.val.app (op U) m) := by
  change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)) _ = _
  exact TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U x hx
    ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val) m

open Tensor.Stalk in
theorem tensorComparison_germ (F G : X.Modules) (x : X)
    (U : Opens X) (hx : x ∈ U) (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    comparison F G x
        (TopCat.Presheaf.germ (tensorObj F G).val.presheaf U x hx
          (tensorSectionOver F G U m n)) =
      TopCat.Presheaf.germ F.val.presheaf U x hx m ⊗ₜ[X.presheaf.stalk x]
        TopCat.Presheaf.germ G.val.presheaf U x hx n := by
  let e := SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso X.sheaf F G
  let P := PresheafOfModules.Monoidal.tensorObj F.val G.val
  have hs :
      (RingedSpace.stalkModuleFunctor x).map e.inv
          ((sheafificationIso F G x).hom
            (TopCat.Presheaf.germ P.presheaf U x hx (m ⊗ₜ n))) =
        TopCat.Presheaf.germ (tensorObj F G).val.presheaf U x hx
          (tensorSectionOver F G U m n) := by
    change RingedSpace.moduleStalkMap x e.inv
      (TopCat.Sheaf.moduleSheafificationStalkComparison X.sheaf P x
        (TopCat.Presheaf.germ P.presheaf U x hx (m ⊗ₜ n))) = _
    calc
      _ = RingedSpace.moduleStalkMap x e.inv
          (TopCat.Presheaf.germ
            ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P).val.presheaf
            U x hx
            (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P).app
              (op U) (m ⊗ₜ n))) :=
        congrArg (RingedSpace.moduleStalkMap x e.inv)
          (TopCat.Sheaf.moduleSheafificationStalkComparison_germ X.sheaf P x U hx (m ⊗ₜ n))
      _ = _ := stalkMap_germ X x e.inv U hx _
  have hc : (RingedSpace.stalkModuleFunctor x).map e.inv ≫ comparison F G x =
      (sheafificationIso F G x).inv ≫
        PresheafOfModules.Tensor.Stalk.comparison F.val G.val x := by
    exact (congrArg
      (fun k => k ≫ (sheafificationIso F G x).inv ≫
        PresheafOfModules.Tensor.Stalk.comparison F.val G.val x)
      (e.map_inv_hom_id (RingedSpace.stalkModuleFunctor x))).trans (Category.id_comp _)
  have hc' : (sheafificationIso F G x).hom ≫
      (RingedSpace.stalkModuleFunctor x).map e.inv ≫ comparison F G x =
        PresheafOfModules.Tensor.Stalk.comparison F.val G.val x :=
    (congrArg (fun k => (sheafificationIso F G x).hom ≫ k) hc).trans
      ((sheafificationIso F G x).hom_inv_id_assoc _)
  calc
    _ = comparison F G x
        ((RingedSpace.stalkModuleFunctor x).map e.inv
          ((sheafificationIso F G x).hom
            (TopCat.Presheaf.germ P.presheaf U x hx (m ⊗ₜ n)))) :=
      congrArg (comparison F G x) hs.symm
    _ = PresheafOfModules.Tensor.Stalk.comparison F.val G.val x
        (TopCat.Presheaf.germ P.presheaf U x hx (m ⊗ₜ n)) :=
      congrArg (fun k => k (TopCat.Presheaf.germ P.presheaf U x hx (m ⊗ₜ n))) hc'
    _ = _ := PresheafOfModules.Tensor.Stalk.comparison_germ_tmul F.val G.val x U hx m n

open Tensor.Stalk in
/-- The inverse comparison sends a pure tensor of local germs to the germ of the corresponding
local pure tensor section. -/
theorem tensorComparisonInv_germ (F G : X.Modules) (x : X)
    (U : Opens X) (hx : x ∈ U) (m : F.val.obj (op U)) (n : G.val.obj (op U)) :
    comparisonInv F G x
        (TopCat.Presheaf.germ F.val.presheaf U x hx m ⊗ₜ[X.presheaf.stalk x]
          TopCat.Presheaf.germ G.val.presheaf U x hx n) =
      TopCat.Presheaf.germ (tensorObj F G).val.presheaf U x hx
        (tensorSectionOver F G U m n) := by
  let m' := TopCat.Presheaf.germ (tensorObj F G).val.presheaf U x hx
    (tensorSectionOver F G U m n)
  calc
    _ = comparisonInv F G x (comparison F G x m') :=
      congrArg (comparisonInv F G x)
        (tensorComparison_germ X F G x U hx m n).symm
    _ = _ := congrArg (fun k : source F G x ⟶ source F G x => k m')
      (comparison_hom_inv_id F G x)

end SectionNonvanishing

section Nonvanishing

variable [∀ x : X, IsLocalRing (X.presheaf.stalk x)]

/-- For an invertible module sheaf, the stalkwise nonvanishing locus of a global section is
open. -/
@[stacks 01CY "openness"]
theorem sectionNonvanishingLocus_isOpen (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    IsOpen (sectionNonvanishingLocus X ℒ s) := by
  classical
  let ℒ' := MonoidalCategory.isInvertibleObject.inverse ℒ
  let a : tensorObj ℒ ℒ' ≅ SheafOfModules.unit X.ringCatSheaf :=
    MonoidalCategory.isInvertibleObject.tensorInverseIso ℒ ≪≫ (unitIsoTensorUnit X).symm
  let e (x : X) := ((Tensor.Stalk.comparisonIso ℒ ℒ' x).symm ≪≫
    (stalkModuleFunctor x).mapIso a).toLinearEquiv.trans (unitStalkLinearEquiv x)
  have pairing (U : Opens X) (t : ℒ'.val.obj (op U)) (y : X) (hy : y ∈ U) :
      e y (TopCat.Presheaf.Γgerm ℒ.val.presheaf y (s.1 (op ⊤)) ⊗ₜ
        TopCat.Presheaf.germ ℒ'.val.presheaf U y hy t) =
      unitStalkLinearEquiv y
        (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U y hy
          (a.hom.val.app (op U) (Tensor.Stalk.tensorSectionOver ℒ ℒ' U (s.1 (op U)) t))) := by
    have hs := s.2 (homOfLE (show U ≤ ⊤ from le_top)).op
    change ℒ.val.map (homOfLE (show U ≤ ⊤ from le_top)).op (s.1 (op ⊤)) = s.1 (op U) at hs
    have hg : TopCat.Presheaf.Γgerm ℒ.val.presheaf y (s.1 (op ⊤)) =
        TopCat.Presheaf.germ ℒ.val.presheaf U y hy (s.1 (op U)) := by
      rw [← hs]
      exact (TopCat.Presheaf.Γgerm_res_apply ℒ.val.presheaf y hy _).symm
    rw [hg]
    change unitStalkLinearEquiv y
      (moduleStalkMap y a.hom (Tensor.Stalk.comparisonInv ℒ ℒ' y _)) = _
    rw [SectionNonvanishing.tensorComparisonInv_germ X, SectionNonvanishing.stalkMap_germ X]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n, hn⟩ := SectionNonvanishing.exists_pairing_eq_one (e x) _ hx
  obtain ⟨U, hxU, t, ht⟩ := TopCat.Presheaf.exists_germ_eq ℒ'.val.presheaf n
  let p := a.hom.val.app (op U) (Tensor.Stalk.tensorSectionOver ℒ ℒ' U (s.1 (op U)) t)
  have hp : TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf
      U x hxU p =
      TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf U x hxU
        (1 : X.presheaf.obj (op U)) := by
    apply (unitStalkLinearEquiv x).injective
    rw [← pairing U t x hxU, ht, hn]
    change 1 = SheafOfModules.unitStalkLinearMap X.sheaf x _
    rw [SheafOfModules.unitStalkLinearMap_germ]
    exact (map_one (X.presheaf.germ U x hxU).hom).symm
  obtain ⟨W, hxW, i, j, hij⟩ := TopCat.Presheaf.germ_eq
    (SheafOfModules.unit X.ringCatSheaf).val.presheaf x hxU hxU p (1 : X.presheaf.obj (op U)) hp
  refine ⟨W, ?_, W.isOpen, hxW⟩
  intro y hy
  apply SectionNonvanishing.nonvanishing_of_pairing_eq_one (e y) _
    (TopCat.Presheaf.germ ℒ'.val.presheaf U y (i.le hy) t)
  rw [pairing U t y (i.le hy)]
  have hg := congrArg
    (TopCat.Presheaf.germ (SheafOfModules.unit X.ringCatSheaf).val.presheaf W y hy) hij
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hg
  rw [hg]
  change SheafOfModules.unitStalkLinearMap X.sheaf y _ = 1
  rw [SheafOfModules.unitStalkLinearMap_germ]
  exact map_one (X.presheaf.germ U y (j.le hy)).hom

/-- The open subset cut out by the nonvanishing locus of a global section of an invertible module
sheaf. Its carrier is the stalkwise locus `sectionNonvanishingLocus X ℒ s`. -/
@[stacks 01CY "nonvanishing open"]
def sectionNonvanishingOpen (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) : Opens X :=
  ⟨sectionNonvanishingLocus X ℒ s, sectionNonvanishingLocus_isOpen X ℒ s⟩

/-- The carrier of `sectionNonvanishingOpen` is the stalkwise nonvanishing locus used to define
it. -/
@[simp]
theorem coe_sectionNonvanishingOpen (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    (sectionNonvanishingOpen X ℒ s : Set X) = sectionNonvanishingLocus X ℒ s := rfl

/-- Multiplication by an invertible-sheaf section is an isomorphism on any open
contained in its stalkwise nonvanishing locus. This form separates invertibility
from the independent openness theorem. -/
theorem isIso_sectionOverHom_of_subset_nonvanishingLocus (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ] (s : ℒ.sections) (U : Opens X)
    (hU : (U : Set X) ⊆ sectionNonvanishingLocus X ℒ s) :
    IsIso (sectionOverHom X ℒ s U) := by
  apply isIso_sectionOverHom_of_stalk_smul_bijective
  intro x hx
  let ℒ' := MonoidalCategory.isInvertibleObject.inverse ℒ
  let e := (Tensor.Stalk.comparisonIso ℒ ℒ' x).symm ≪≫
    (stalkModuleFunctor x).mapIso
      (MonoidalCategory.isInvertibleObject.tensorInverseIso ℒ ≪≫
        (unitIsoTensorUnit X).symm)
  exact SectionNonvanishing.bijective_smul_of_local_tensorInverse
    (e.toLinearEquiv.trans (unitStalkLinearEquiv x)) _ (hU hx)

/-- On the nonvanishing open of a global section of an invertible module sheaf, the restricted
section induces an isomorphism from the structure module. -/
@[stacks 01CY "trivialization"]
instance isIso_restrictedSection_sectionNonvanishingOpen (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    IsIso (sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s)) := by
  exact isIso_sectionOverHom_of_subset_nonvanishingLocus X ℒ s
    (sectionNonvanishingOpen X ℒ s) (fun _ hx ↦ hx)

/-- The restricted nonvanishing section has a canonical inverse morphism. Under the
tensor-inverse/internal-Hom comparison, this is the corresponding inverse section. -/
@[stacks 01CY "inverse section"]
noncomputable def sectionOverInv (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    ℒ.over (sectionNonvanishingOpen X ℒ s) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over (sectionNonvanishingOpen X ℒ s)) :=
  inv (sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s))

/-- The restricted section followed by `sectionOverInv` is the identity. -/
theorem sectionOverHom_comp_inv (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s) ≫
        sectionOverInv X ℒ s = 𝟙 _ := by
  exact CategoryTheory.IsIso.hom_inv_id _

/-- `sectionOverInv` followed by the restricted section is the identity. -/
theorem sectionOverInv_comp_hom (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    sectionOverInv X ℒ s ≫
        sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s) = 𝟙 _ := by
  exact CategoryTheory.IsIso.inv_hom_id _

/-- Dividing a scalar multiple of the nonvanishing section recovers the scalar. -/
@[simp]
theorem sectionOverInv_app_smul (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ] (s : ℒ.sections)
    (V : Over (sectionNonvanishingOpen X ℒ s))
    (r : X.ringCatSheaf.obj.obj (op V.left)) :
    (sectionOverInv X ℒ s).val.app (op V) ((@SMul.smul _ (ℒ.val.obj (op V.left))
      (inferInstanceAs (SMul (X.ringCatSheaf.obj.obj (op V.left))
        (ℒ.val.obj (op V.left)))) r (s.1 (op V.left)))) = r := by
  have h := congrArg (fun f ↦ f.val.app (op V) r) (sectionOverHom_comp_inv X ℒ s)
  change (sectionOverInv X ℒ s).val.app (op V)
    ((sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s)).val.app (op V) r) = r at h
  rwa [sectionOverHom_app] at h

/-- Multiplying the quotient of a section by the nonvanishing section recovers it. -/
@[simp]
theorem sectionOverInv_app_smul_section (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ] (s : ℒ.sections)
    (V : Over (sectionNonvanishingOpen X ℒ s)) (m : ℒ.val.obj (op V.left)) :
    (@SMul.smul _ (ℒ.val.obj (op V.left))
      (inferInstanceAs (SMul (X.ringCatSheaf.obj.obj (op V.left))
        (ℒ.val.obj (op V.left))))
      ((sectionOverInv X ℒ s).val.app (op V) m) (s.1 (op V.left))) = m := by
  have h := congrArg (fun f ↦ f.val.app (op V) m) (sectionOverInv_comp_hom X ℒ s)
  change (sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s)).val.app (op V)
    ((sectionOverInv X ℒ s).val.app (op V) m) = m at h
  rwa [sectionOverHom_app] at h

/-- Division by the nonvanishing section commutes with restriction to a smaller open. -/
theorem sectionOverInv_app_restrict (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ] (s : ℒ.sections)
    {V W : Over (sectionNonvanishingOpen X ℒ s)} (i : V ⟶ W)
    (m : ℒ.val.obj (op W.left)) :
    X.presheaf.map i.left.op ((sectionOverInv X ℒ s).val.app (op W) m) =
      (sectionOverInv X ℒ s).val.app (op V) (ℒ.val.map i.left.op m) := by
  exact (PresheafOfModules.naturality_apply (sectionOverInv X ℒ s).val i.op m).symm

namespace SectionNonvanishing

/-- The restricted nonvanishing section, bundled as a trivialization of the invertible module
by the structure module on its nonvanishing open. -/
@[stacks 01CY "bundled trivialization"]
noncomputable def trivialization (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    SheafOfModules.unit (X.ringCatSheaf.over (sectionNonvanishingOpen X ℒ s)) ≅
      ℒ.over (sectionNonvanishingOpen X ℒ s) where
  hom := sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s)
  inv := sectionOverInv X ℒ s
  hom_inv_id := sectionOverHom_comp_inv X ℒ s
  inv_hom_id := sectionOverInv_comp_hom X ℒ s

/-- The forward map of the nonvanishing trivialization is the restricted section. -/
@[simp, stacks 01CY "bundled trivialization forward map"]
theorem trivialization_hom (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    (trivialization X ℒ s).hom =
      sectionOverHom X ℒ s (sectionNonvanishingOpen X ℒ s) := rfl

/-- The inverse map of the nonvanishing trivialization is `sectionOverInv`. -/
@[simp, stacks 01CY "bundled trivialization inverse map"]
theorem trivialization_inv (ℒ : X.Modules)
    [MonoidalCategory.isInvertibleObject ℒ]
    (s : ℒ.sections) :
    (trivialization X ℒ s).inv = sectionOverInv X ℒ s := rfl

end SectionNonvanishing

end Nonvanishing

end AlgebraicGeometry.RingedSpace
