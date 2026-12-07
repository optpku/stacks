module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Monoid
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of Koszul algebras

A linear form on a module sheaf is an object over the structure module.  A morphism of linear
forms induces the exterior-power map in every degree; these maps assemble into a chain map and,
functorially, into a morphism of commutative Koszul algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

-- Universe-bounded tensor-colimit preservation makes the induced structures larger.
set_option synthInstance.maxSize 1024

universe u v u₁ v₁

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The category of module sheaves equipped with a linear form to the structure module. -/
@[stacks 062K "linear forms defining Koszul complexes"]
abbrev LinearForm := Over (unitModule J O)

set_option backward.isDefEq.respectTransparency false in
private theorem koszulDifferential_map
    {R : Type u₁} [CommRing R] {E E' : Type v₁}
    [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
    (f : E →ₗ[R] E') (phi : E →ₗ[R] R) (psi : E' →ₗ[R] R)
    (h : psi.comp f = phi) (n : ℕ) :
    ModuleCat.exteriorPower.map (M := ModuleCat.of R E) (N := ModuleCat.of R E')
        (ModuleCat.ofHom f) (n + 1) ≫ koszulDifferential psi n =
      koszulDifferential phi n ≫
        ModuleCat.exteriorPower.map (M := ModuleCat.of R E) (N := ModuleCat.of R E')
          (ModuleCat.ofHom f) n := by
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  ext v
  change (koszulDifferentialLinearMap psi n)
      ((ModuleCat.Hom.hom (ModuleCat.exteriorPower.map (ModuleCat.ofHom f) (n + 1)))
        ((ModuleCat.exteriorPower.mk v))) =
    (ModuleCat.Hom.hom (ModuleCat.exteriorPower.map (ModuleCat.ofHom f) n))
      ((koszulDifferentialLinearMap phi n) ((ModuleCat.exteriorPower.mk v)))
  rw [ModuleCat.exteriorPower.map_mk]
  change (koszulDifferentialLinearMap psi n)
      ((exteriorPower.ιMulti R (n + 1)) (fun i ↦ f (v i))) =
    (ModuleCat.Hom.hom (ModuleCat.exteriorPower.map (ModuleCat.ofHom f) n))
      ((koszulDifferentialLinearMap phi n) ((exteriorPower.ιMulti R (n + 1)) v))
  rw [koszulDifferentialLinearMap_apply_ιMulti_eq_sum,
    koszulDifferentialLinearMap_apply_ιMulti_eq_sum]
  simp only [map_sum, map_smul]
  have hmap (k : Fin (n + 1)) :
      (ModuleCat.Hom.hom (ModuleCat.exteriorPower.map (ModuleCat.ofHom f) n))
          ((exteriorPower.ιMulti R n) (fun i ↦ v (k.succAbove i))) =
        (exteriorPower.ιMulti R n) (fun i ↦ f (v (k.succAbove i))) := by
    change (ModuleCat.Hom.hom (ModuleCat.exteriorPower.map (ModuleCat.ofHom f) n))
          (ModuleCat.exteriorPower.mk (fun i ↦ v (k.succAbove i))) = _
    rw [ModuleCat.exteriorPower.map_mk]
    rfl
  simp_rw [hmap]
  have hh (k : Fin (n + 1)) : psi (f (v k)) = phi (v k) := by
    simpa only [LinearMap.comp_apply] using congrArg (fun q : E →ₗ[R] R => q (v k)) h
  simp_rw [hh]

set_option backward.isDefEq.respectTransparency false in
private theorem presheaf_differential_map {phi psi : LinearForm O} (f : phi ⟶ psi) (n : ℕ) :
    ExteriorPower.presheafMap O f.left (n + 1) ≫ presheafDifferential O psi.hom n =
      presheafDifferential O phi.hom n ≫ ExteriorPower.presheafMap O f.left n := by
  apply PresheafOfModules.hom_ext
  intro U
  change ModuleCat.exteriorPower.map (ModuleCat.ofHom _) (n + 1) ≫
      koszulDifferential _ n = koszulDifferential _ n ≫
        ModuleCat.exteriorPower.map (ModuleCat.ofHom _) n
  have hw := congrArg (fun q => q.val.app U) (Over.w f)
  have hcomp := congrArg (fun q => ModuleCat.Hom.hom q) hw
  have hlin :
      (ModuleCat.Hom.hom ((Over.hom psi).val.app U)).comp
          (ModuleCat.Hom.hom ((Over.Hom.left f).val.app U)) =
        ModuleCat.Hom.hom ((Over.hom phi).val.app U) := by
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp] using hcomp
  letI : CommRing (O.obj.obj U) := inferInstance
  exact koszulDifferential_map
    (R := O.obj.obj U)
    (E := ((Over.left phi).val.obj U))
    (E' := ((Over.left psi).val.obj U))
    (ModuleCat.Hom.hom ((Over.Hom.left f).val.app U))
    (ModuleCat.Hom.hom ((Over.hom phi).val.app U))
    (ModuleCat.Hom.hom ((Over.hom psi).val.app U)) hlin n

set_option backward.isDefEq.respectTransparency false in
private theorem differential_map {phi psi : LinearForm O} (f : phi ⟶ psi) (n : ℕ) :
    ExteriorPower.map O f.left (n + 1) ≫ differential O psi.hom n =
      differential O phi.hom n ≫ ExteriorPower.map O f.left n := by
  change (moduleSheafification O).map (ExteriorPower.presheafMap O f.left (n + 1)) ≫
      (moduleSheafification O).map (presheafDifferential O psi.hom n) =
    (moduleSheafification O).map (presheafDifferential O phi.hom n) ≫
      (moduleSheafification O).map (ExteriorPower.presheafMap O f.left n)
  rw [← (moduleSheafification O).map_comp, ← (moduleSheafification O).map_comp]
  rw [presheaf_differential_map O f n]

/-- The chain map of Koszul complexes induced by a morphism of linear forms. -/
@[stacks 062K "functoriality map of Koszul complexes"]
noncomputable def map {phi psi : LinearForm O} (f : phi ⟶ psi) :
    complex O phi.hom ⟶ complex O psi.hom where
  f n := ExteriorPower.map O f.left n
  comm' i j h := by
    change j + 1 = i at h
    subst i
    rw [complex_d, complex_d]
    exact differential_map O f j

/-- In degree `n`, the Koszul chain map is the corresponding exterior-power map. -/
@[simp]
theorem map_f {phi psi : LinearForm O} (f : phi ⟶ psi) (n : ℕ) :
    (map O f).f n = ExteriorPower.map O f.left n := rfl

/-- Exterior-power maps commute with the Koszul differential in every degree. -/
@[stacks 062K "naturality of the Koszul differential", reassoc]
theorem map_differential {phi psi : LinearForm O} (f : phi ⟶ psi) (n : ℕ) :
    ExteriorPower.map O f.left (n + 1) ≫ differential O psi.hom n =
      differential O phi.hom n ≫ ExteriorPower.map O f.left n := differential_map O f n

/-- The Koszul chain map of an identity morphism is the identity. -/
theorem map_id (phi : LinearForm O) :
    map O (𝟙 phi) = 𝟙 (complex O phi.hom) := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [map_f, HomologicalComplex.id_f]
  exact (ExteriorPower.functor O n).map_id phi.left

/-- Koszul chain maps preserve composition. -/
theorem map_comp {phi psi chi : LinearForm O} (f : phi ⟶ psi) (g : psi ⟶ chi) :
    map O (f ≫ g) = map O f ≫ map O g := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [map_f, HomologicalComplex.comp_f]
  exact (ExteriorPower.functor O n).map_comp f.left g.left

/-- The Koszul chain-complex functor on module sheaves with a chosen linear form. -/
@[stacks 062K "Koszul chain-complex functor"]
noncomputable def complexFunctor :
    LinearForm O ⥤ ChainComplex (ringedSiteModuleCategory J O) ℕ where
  obj phi := complex O phi.hom
  map := map O
  map_id := map_id O
  map_comp := map_comp O

/-- The Koszul-complex functor sends a linear form to its Koszul complex. -/
@[simp]
theorem complexFunctor_obj (phi : LinearForm O) :
    (complexFunctor O).obj phi = complex O phi.hom := rfl

/-- On morphisms, the Koszul-complex functor is the degreewise exterior-power map. -/
@[simp]
theorem complexFunctor_map {phi psi : LinearForm O} (f : phi ⟶ psi) :
    (complexFunctor O).map f = map O f := rfl

/-- The Koszul chain map preserves the exterior unit. -/
theorem map_one {phi psi : LinearForm O} (f : phi ⟶ psi) :
    oneHom O phi.hom ≫ map O f = oneHom O psi.hom := by
  apply HomologicalComplex.Monoidal.unitHom_ext
  rw [HomologicalComplex.Monoidal.unitHomComponent_comp,
    oneHom_component, oneHom_component, map_f]
  have h := congrArg (fun k ↦ k 0) (ExteriorPower.mapHom_one O f.left)
  exact h

/-- The Koszul chain map preserves exterior multiplication. -/
theorem map_mul {phi psi : LinearForm O} (f : phi ⟶ psi) :
    mulHom O phi.hom ≫ map O f =
      (map O f ⊗ₘ map O f) ≫ mulHom O psi.hom := by
  apply HomologicalComplex.Monoidal.tensorHom_ext
  intro n m
  change HomologicalComplex.Monoidal.tensorHomComponent
      (mulHom O phi.hom ≫ map O f) n m =
    HomologicalComplex.Monoidal.tensorHomComponent
      (HomologicalComplex.tensorHom (map O f) (map O f) ≫
        mulHom O psi.hom) n m
  rw [HomologicalComplex.Monoidal.tensorHomComponent_comp,
    HomologicalComplex.Monoidal.tensorHomComponent_tensorHom,
    mulHom_component, mulHom_component, map_f]
  exact (ExteriorPower.mul_naturality O f.left n m).symm

/-- The commutative-monoid morphism of Koszul algebras induced by a morphism of linear forms. -/
@[stacks 062K "functoriality map of Koszul algebras"]
noncomputable def commMonMap {phi psi : LinearForm O} (f : phi ⟶ psi) :
    commMon O phi.hom ⟶ commMon O psi.hom :=
  CommMon.homMk (Mon.Hom.mk' (map O f) (map_one O f) (map_mul O f))

/-- Forgetting multiplication from a Koszul-algebra map recovers its Koszul chain map. -/
@[simp]
theorem commMonMap_hom {phi psi : LinearForm O} (f : phi ⟶ psi) :
    (commMonMap O f).hom.hom = map O f := rfl

/-- In degree `n`, a Koszul-algebra map is the corresponding exterior-power map. -/
@[simp]
theorem commMonMap_hom_f {phi psi : LinearForm O} (f : phi ⟶ psi) (n : ℕ) :
    (commMonMap O f).hom.hom.f n = ExteriorPower.map O f.left n := rfl

/-- The Koszul-algebra map of an identity morphism is the identity. -/
theorem commMonMap_id (phi : LinearForm O) :
    commMonMap O (𝟙 phi) = 𝟙 (commMon O phi.hom) := by
  apply CommMon.hom_ext _ _
  exact map_id O phi

/-- Koszul-algebra maps preserve composition. -/
theorem commMonMap_comp {phi psi chi : LinearForm O}
    (f : phi ⟶ psi) (g : psi ⟶ chi) :
    commMonMap O (f ≫ g) = commMonMap O f ≫ commMonMap O g := by
  apply CommMon.hom_ext _ _
  exact map_comp O f g

/-- The functor assigning its commutative Koszul algebra to a module sheaf with a linear form. -/
@[stacks 062K "commutative Koszul-algebra functor"]
noncomputable def commMonFunctor :
    LinearForm O ⥤ CommMon (ChainComplex (ringedSiteModuleCategory J O) ℕ) where
  obj phi := commMon O phi.hom
  map := commMonMap O
  map_id := commMonMap_id O
  map_comp := commMonMap_comp O

/-- The commutative Koszul-algebra functor sends a linear form to its bundled Koszul algebra. -/
@[simp]
theorem commMonFunctor_obj (phi : LinearForm O) :
    (commMonFunctor O).obj phi = commMon O phi.hom := rfl

/-- On morphisms, the commutative Koszul-algebra functor uses the canonical Koszul-algebra
map. -/
@[simp]
theorem commMonFunctor_map {phi psi : LinearForm O} (f : phi ⟶ psi) :
    (commMonFunctor O).map f = commMonMap O f := rfl

/-- Forgetting the algebra structure from the Koszul-algebra functor gives the Koszul
chain-complex functor. -/
theorem commMonFunctor_comp_forget :
    commMonFunctor O ⋙
        CommMon.forget (ChainComplex (ringedSiteModuleCategory J O) ℕ) =
      complexFunctor O := by
  rfl

end SheafOfModules.RingedSite.Koszul
