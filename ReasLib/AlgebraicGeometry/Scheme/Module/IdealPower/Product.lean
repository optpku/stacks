module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Products of ideal powers with scheme modules

This file constructs the subobjects obtained by applying powers of an ideal sheaf to
subobjects of scheme modules, together with their affine section descriptions and filtration
order.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The image subobject I^n 𝒢 obtained by applying the nth power of an ideal sheaf to a
subobject 𝒢 of a scheme module. -/
noncomputable def idealPowerSmulSubobject
    {ℱ : X.Modules} (I : X.IdealSheafData) (𝒢 : Subobject ℱ) (n : ℕ) : Subobject ℱ :=
  imageSubobject
    (SheafOfModules.RingedSite.IdealSheaf.action (I ^ n).toSubobject (𝒢 : X.Modules) ≫
      𝒢.arrow)

/-- The image subobject I^n ℱ obtained by applying the nth power of an ideal sheaf to a
scheme module. -/
noncomputable abbrev idealPowerProductSubobject
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) : Subobject ℱ :=
  idealPowerSmulSubobject I (⊤ : Subobject ℱ) n

namespace IdealPowerProduct

/-- Multiplication by a coefficient in `I ^ m` sends `I ^ n F` into `I ^ (m + n) F`. -/
@[stacks 02O8 "homogeneous ideal-power action factors through the product filtration"]
theorem homogeneousAction_factors
    {A : Type u} [CommRing A] (I : Ideal A)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) {m n : ℕ} (a : (I ^ m : Ideal A)) :
    (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F
        (m + n)).Factors
      ((idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow ≫
        RingedSpace.globalSectionMul ((Scheme.Hom.globalSectionsMap f) a.1) F) := sorry

/-- The degree-`m` coefficient action `I ^ n F ⟶ I ^ (m + n) F`. -/
@[stacks 02O8 "homogeneous action between ideal-power products"]
noncomputable def actionMap
    {A : Type u} [CommRing A] (I : Ideal A)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) {m n : ℕ} (a : (I ^ m : Ideal A)) :
    (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n :
      X.Modules) ⟶
      (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F
        (m + n) : X.Modules) :=
  (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F
    (m + n)).factorThru
      ((idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow ≫
        RingedSpace.globalSectionMul ((Scheme.Hom.globalSectionsMap f) a.1) F)
      (homogeneousAction_factors I f F a)

/-- The homogeneous ideal-power action followed by the target inclusion is multiplication by the
corresponding global coefficient. -/
@[simp, stacks 02O8 "homogeneous ideal-power action inclusion formula"]
theorem actionMap_arrow
    {A : Type u} [CommRing A] (I : Ideal A)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (F : X.Modules) {m n : ℕ} (a : (I ^ m : Ideal A)) :
    actionMap I f F a ≫
        (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F
          (m + n)).arrow =
      (idealPowerProductSubobject ((idealSheafDataOfIdealOnSpec I).comap f) F n).arrow ≫
        RingedSpace.globalSectionMul ((Scheme.Hom.globalSectionsMap f) a.1) F := sorry

end IdealPowerProduct

namespace IdealPowerSmul

/-- On an affine open U, the sections of I^n 𝒢 form the submodule I(U)^n • 𝒢(U). -/
theorem sectionsSubmodule_eq_smul
    {ℱ : X.Modules} (I : X.IdealSheafData) (𝒢 : Subobject ℱ)
    [((𝒢 : X.Modules)).IsQuasicoherent] (U : X.affineOpens) (n : ℕ) :
    subobjectSectionsSubmoduleOnAffineOpen (idealPowerSmulSubobject I 𝒢 n) U =
      I.ideal U ^ n • subobjectSectionsSubmoduleOnAffineOpen 𝒢 U := sorry

end IdealPowerSmul

namespace IdealPowerProduct

/-- On an affine open U, the sections of I^n ℱ form the submodule I(U)^n • ℱ(U). -/
theorem sectionsSubmodule_eq_smul
    (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) :
    subobjectSectionsSubmoduleOnAffineOpen (idealPowerProductSubobject I ℱ n) U =
      I.ideal U ^ n •
        (⊤ : Submodule Γ(X, U.1) (ℱ.val.obj (Opposite.op U.1))) := sorry

/-- Multiplication by successive ideal powers defines a descending filtration of every scheme
module. -/
theorem antitone
    (I : X.IdealSheafData) (ℱ : X.Modules) (n : ℕ) :
    idealPowerProductSubobject I ℱ (n + 1) ≤
      idealPowerProductSubobject I ℱ n := sorry

namespace RestrictArrowIsIso

open CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct
open SheafOfModules.RingedSite

set_option backward.isDefEq.respectTransparency false

private theorem tensorUnitComparison {X : Scheme.{u}} (M : X.Modules) :
    (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso X.𝒪
        (SheafOfModules.unit X.ringCatSheaf) M).inv ≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom =
    (moduleSheafification X.𝒪).map (λ_ M.val).hom ≫
      (SheafOfModules.RingedSite.moduleSheafificationValIso X.𝒪 M).hom := by
  simp only [SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso,
    Iso.trans_inv, MonoidalCategory.tensorIso_inv, Iso.symm_inv, Iso.trans_hom,
    MonoidalCategory.whiskerRightIso_hom]
  have hrest : (SheafOfModules.RingedSite.valRestrictionIso X.𝒪
      (SheafOfModules.unit X.ringCatSheaf)).hom = 𝟙 _ := by
    ext V
    rfl
  have hU :
      (SheafOfModules.RingedSite.moduleSheafificationValIso X.𝒪
        (SheafOfModules.unit X.ringCatSheaf)).hom ≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪)).hom =
      (Functor.Monoidal.εIso (moduleSheafification X.𝒪)).inv := by
    change ((moduleSheafification X.𝒪).map
        (SheafOfModules.RingedSite.valRestrictionIso X.𝒪
          (SheafOfModules.unit X.ringCatSheaf)).hom ≫
        (SheafOfModules.RingedSite.moduleSheafificationAdjunction X.𝒪).counit.app
          (SheafOfModules.unit X.ringCatSheaf)) ≫
        inv ((SheafOfModules.RingedSite.moduleSheafificationAdjunction X.𝒪).counit.app
          (SheafOfModules.unit X.ringCatSheaf)) ≫
        (Functor.Monoidal.εIso (moduleSheafification X.𝒪)).inv = _
    rw (config := { transparency := .all }) [hrest, CategoryTheory.Functor.map_id,
      Category.id_comp, IsIso.hom_inv_id_assoc]
  rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  simp only [Category.comp_id, hU, tensorHom_def, Category.assoc,
    leftUnitor_naturality]
  simp only [Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_inv]
  exact Functor.OplaxMonoidal.left_unitality_hom_assoc (moduleSheafification X.𝒪)
    M.val (SheafOfModules.RingedSite.moduleSheafificationValIso X.𝒪 M).hom

private theorem sheafifyEvaluation {X : Scheme.{u}} (M : X.Modules)
    (P : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) (θ : P ⟶ M.val) :
    moduleSheafificationUnitToVal X.𝒪 P ≫
      ((moduleSheafification X.𝒪).map θ).val ≫
      (moduleSheafificationValIso X.𝒪 M).hom.val = θ := by
  have hrest : (valRestrictionIso X.𝒪 M).hom = 𝟙 _ := by ext U; rfl
  have h := ((moduleSheafificationAdjunction X.𝒪).homEquiv P M).apply_symm_apply θ
  dsimp only [moduleSheafificationUnitToVal, moduleSheafificationValIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, hrest,
    CategoryTheory.Functor.map_id, Category.id_comp]
  ext U x
  change (((moduleSheafificationAdjunction X.𝒪).unit.app P ≫
    (moduleSheafificationRightAdjoint X.𝒪).map
      ((moduleSheafification X.𝒪).map θ ≫
        (moduleSheafificationAdjunction X.𝒪).counit.app M)).app U) x = θ.app U x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h
  exact congrArg (fun f : P ⟶ (moduleSheafificationRightAdjoint X.𝒪).obj M ↦
    f.app U x) h

private theorem tensorUnitApply {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (r : Γ(X, V)) (x : M.val.obj (op V)) :
    (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom.val.app
      (op V) (tensorSection X.𝒪 (op V) r x) = r • x := by
  change ((ModuleSheafification.tensorObjIso X.𝒪
    (SheafOfModules.unit X.ringCatSheaf) M).inv ≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom).val.app
      (op V) ((moduleSheafificationUnitToVal X.𝒪 _).app (op V) (r ⊗ₜ x)) = _
  rw [tensorUnitComparison]
  change (moduleSheafificationUnitToVal X.𝒪 _ ≫
    ((moduleSheafification X.𝒪).map (λ_ M.val).hom).val ≫
      (moduleSheafificationValIso X.𝒪 M).hom.val).app (op V) (r ⊗ₜ x) = _
  rw [sheafifyEvaluation]
  rfl

private noncomputable def complementLiftApp
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) (n : ℕ) (V : X.Opens) (hV : V ≤ I.openComplement) :
    M.val.obj (Opposite.op V) →ₗ[Γ(X, V)]
      (idealPowerProductSubobject I M n : X.Modules).val.obj (Opposite.op V) :=
  let t := (Subobject.underlyingIso (𝟙 M)).inv
  let f := SheafOfModules.RingedSite.IdealSheaf.action (I ^ n).toSubobject
    ((⊤ : Subobject M) : X.Modules) ≫ (⊤ : Subobject M).arrow
  let e := (idealSheafPowerModule I n).presheaf.map
    (CategoryTheory.homOfLE hV).op (idealSheafPowerComplementUnit I n)
  ((factorThruImageSubobject f).val.app (Opposite.op V)).hom.comp
    ((SheafOfModules.RingedSite.tensorSectionRight X.𝒪 (Opposite.op V) e).comp
      (t.val.app (Opposite.op V)).hom)

private theorem complementLiftApp_arrow
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) (n : ℕ) (V : X.Opens) (hV : V ≤ I.openComplement)
    (x : M.val.obj (Opposite.op V)) :
    (idealPowerProductSubobject I M n).arrow.val.app (Opposite.op V)
      (complementLiftApp j I hI M n V hV x) = x := by
  let N : X.Modules := (⊤ : Subobject M)
  let t := (Subobject.underlyingIso (𝟙 M)).inv.val.app (op V) x
  let e := (idealSheafPowerModule I n).presheaf.map
    (homOfLE hV).op (idealSheafPowerComplementUnit I n)
  let f := IdealSheaf.action (I ^ n).toSubobject N ≫ (⊤ : Subobject M).arrow
  change ((factorThruImageSubobject f ≫ (imageSubobject f).arrow).val.app (op V))
    (tensorSection X.𝒪 (op V) e t) = x
  rw [imageSubobject_arrow_comp]
  change (⊤ : Subobject M).arrow.val.app (op V)
    ((unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ N ≪≫ λ_ N).hom.val.app (op V)
      (((I ^ n).toSubobject.arrow ▷ N).val.app (op V)
        (tensorSection X.𝒪 (op V) e t))) = x
  have ht := tensorSection_naturality X.𝒪 (I ^ n).toSubobject.arrow (𝟙 N) (op V) e t
  simp only [tensorHom_id] at ht
  erw [ht]
  have he : (I ^ n).toSubobject.arrow.val.app (op V) e = (1 : Γ(X, V)) := by
    dsimp only [e]
    erw [PresheafOfModules.naturality_apply]
    erw [idealSheafPowerComplementUnit_arrow]
    exact (X.presheaf.map (homOfLE hV).op).hom.map_one
  erw [he, tensorUnitApply, one_smul]
  change (((Subobject.underlyingIso (𝟙 M)).inv ≫
    (Subobject.mk (𝟙 M)).arrow).val.app (op V)) x = x
  rw [Subobject.underlyingIso_arrow]
  rfl

private theorem complementLiftApp_naturality
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) (n : ℕ)
    {V W : X.Opens} (i : V ⟶ W) (hW : W ≤ I.openComplement)
    (x : M.val.obj (Opposite.op W)) :
    (idealPowerProductSubobject I M n : X.Modules).presheaf.map i.op
        (complementLiftApp j I hI M n W hW x) =
      complementLiftApp j I hI M n V ((leOfHom i).trans hW)
        (M.presheaf.map i.op x) := by
  let a := (idealPowerProductSubobject I M n).arrow
  haveI : Mono a := inferInstanceAs (Mono (idealPowerProductSubobject I M n).arrow)
  have hmap : Mono ((toPresheaf X).map a) := inferInstance
  have happ : Mono (((toPresheaf X).map a).app (Opposite.op V)) :=
    (NatTrans.mono_iff_mono_app ((toPresheaf X).map a)).mp hmap (Opposite.op V)
  apply (AddCommGrpCat.mono_iff_injective
    (((toPresheaf X).map a).app (Opposite.op V))).mp happ
  change a.val.app (Opposite.op V)
      ((idealPowerProductSubobject I M n : X.Modules).val.map i.op
        (complementLiftApp j I hI M n W hW x)) =
    a.val.app (Opposite.op V)
      (complementLiftApp j I hI M n V _ (M.presheaf.map i.op x))
  rw [PresheafOfModules.naturality_apply]
  simp only [a, complementLiftApp_arrow]
  rfl

private noncomputable def complementLift
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) (n : ℕ) :
    (restrictFunctor j).obj M ⟶
      (restrictFunctor j).obj (idealPowerProductSubobject I M n) where
  val :=
    { app := fun W ↦
        (ModuleCat.restrictScalars (j.appIso W.unop).inv.hom).map
          (ModuleCat.ofHom (R := Γ(X, j ''ᵁ W.unop))
            (X := M.val.obj (Opposite.op (j ''ᵁ W.unop)))
            (Y := (idealPowerProductSubobject I M n : X.Modules).val.obj
              (Opposite.op (j ''ᵁ W.unop)))
            (complementLiftApp j I hI M n _
              (by rw [hI]; exact j.image_le_opensRange W.unop)))
      naturality := by
        intro W Z i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (complementLiftApp_naturality j I hI M n
          (j.opensFunctor.map i.unop) _ x).symm }

private theorem complementLift_arrow
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) (n : ℕ) :
    complementLift j I hI M n ≫
      (restrictFunctor j).map (idealPowerProductSubobject I M n).arrow = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  ext W x
  exact complementLiftApp_arrow j I hI M n _
    (by rw [hI]; exact j.image_le_opensRange W.unop) x

end RestrictArrowIsIso

theorem idealPowerProduct_restrict_arrow_isIso
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    IsIso ((restrictFunctor j).map (idealPowerProductSubobject I M n).arrow) := by
  let f := (restrictFunctor j).map (idealPowerProductSubobject I M n).arrow
  have hf : RestrictArrowIsIso.complementLift j I hI M n ≫ f = 𝟙 _ :=
    RestrictArrowIsIso.complementLift_arrow j I hI M n
  have hleft : f ≫ RestrictArrowIsIso.complementLift j I hI M n = 𝟙 _ := by
    apply SheafOfModules.hom_ext
    ext W x
    let V := j ''ᵁ W.unop
    let a := (idealPowerProductSubobject I M n).arrow
    haveI : Mono a := inferInstanceAs (Mono (idealPowerProductSubobject I M n).arrow)
    have hmap : Mono ((toPresheaf X).map a) := inferInstance
    have happ : Mono (((toPresheaf X).map a).app (Opposite.op V)) :=
      (NatTrans.mono_iff_mono_app ((toPresheaf X).map a)).mp hmap (Opposite.op V)
    apply (AddCommGrpCat.mono_iff_injective
      (((toPresheaf X).map a).app (Opposite.op V))).mp happ
    exact RestrictArrowIsIso.complementLiftApp_arrow j I hI M n V
      (by rw [hI]; exact j.image_le_opensRange W.unop) _
  exact ⟨⟨RestrictArrowIsIso.complementLift j I hI M n, hleft, hf⟩⟩

end IdealPowerProduct

theorem idealPowerProduct_restrict_arrow_isIso
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (I : X.IdealSheafData) (hI : I.openComplement = j.opensRange)
    (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    IsIso ((restrictFunctor j).map (idealPowerProductSubobject I M n).arrow) :=
  IdealPowerProduct.idealPowerProduct_restrict_arrow_isIso j I hI M n

end AlgebraicGeometry.Scheme.Modules
