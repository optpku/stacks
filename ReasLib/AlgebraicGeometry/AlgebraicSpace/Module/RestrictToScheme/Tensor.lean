module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Restriction of kernels, tensors, and inverse modules to schemes -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.isInvertibleObject
open CategoryTheory.ExactPairing

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- The specified sectionwise tensor comparison is invertible on QCoh inputs.
The tensor objects and the forward section pairing are already specified. -/
theorem restrictTensorLax_isIso {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] : IsIso (restrictTensorLax A B) :=
  restrictTensorLax_isIso_descent A B

/-- The restriction-tensor comparison is an isomorphism on quasi-coherent modules. -/
instance instIsIso_restrictTensorLax {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] : IsIso (restrictTensorLax A B) :=
  restrictTensorLax_isIso A B

/-- On quasi-coherent inputs the restriction-tensor comparison is bijective on sections. -/
theorem restrictTensorLax_bijective {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] (V : U.left.Opensᵒᵖ) :
    Function.Bijective ((restrictTensorLax A B).val.app V).hom := by
  let F := SheafOfModules.forget U.left.ringCatSheaf ⋙
    PresheafOfModules.evaluation U.left.ringCatSheaf.obj V
  let e := asIso (restrictTensorLax A B)
  letI : IsIso (F.map e.hom) := (F.mapIso e).isIso_hom
  exact ConcreteCategory.bijective_of_isIso (F.map e.hom)

/-- Restriction of the tensor product, with the fixed comparison as forward map.
The inverse is the unique inverse of that fixed morphism. -/
def restrictTensorIso {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    ((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules) ≅
      (restrictToScheme U).obj (A ⊗ B) :=
  asIso (restrictTensorLax A B)

/-- The oplax comparison is the unique inverse of the specified lax comparison. -/
def restrictTensorOplax {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    (restrictToScheme U).obj (A ⊗ B) ⟶
      ((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules) :=
  (restrictTensorIso A B).inv

@[simp]
theorem restrictTensorLax_oplax {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    restrictTensorLax A B ≫ restrictTensorOplax A B = 𝟙 _ :=
  (restrictTensorIso A B).hom_inv_id

@[simp]
theorem restrictTensorOplax_lax {U : Over S} (A B : (ofOver U).Modules)
    [A.IsQuasicoherent] [B.IsQuasicoherent] :
    restrictTensorOplax A B ≫ restrictTensorLax A B = 𝟙 _ :=
  (restrictTensorIso A B).inv_hom_id

/-- Restriction of the monoidal unit. -/
def restrictMonoidalUnitIso (U : Over S) :
    (restrictToScheme U).obj (𝟙_ (ofOver U).Modules) ≅ 𝟙_ U.left.Modules :=
  (restrictToScheme U).mapIso (PullbackTensor.structureUnitIso (ofOver U)).symm ≪≫
    { hom := RestrictToScheme.unitMapInv U
      inv := RestrictToScheme.unitMap U
      hom_inv_id := RestrictToScheme.unitMapInv_unitMap U
      inv_hom_id := RestrictToScheme.unitMap_unitMapInv U } ≪≫
    RingedSpace.unitIsoTensorUnit U.left.toRingedSpace

section TensorUnitLaws

open SheafOfModules.RingedSite

set_option backward.isDefEq.respectTransparency false

/-- The transported left unitor on the original section pairing is scalar multiplication. -/
theorem moduleTensorSection_leftUnitor {X : AlgebraicSpace S} (A : X.Modules)
    (V : (smallEtaleSite X)ᵒᵖ) (r : (commStructureSheaf X).obj.obj V)
    (x : A.val.obj V) :
    ((λ_ A).hom.val.app V).hom
      (RelativeProj.moduleTensorSection (𝟙_ X.Modules) A
        ((structureModuleIsoTensorUnit X).hom.val.app V r) x) = r • x := by
  let T := toCommModules X
  letI : T.Monoidal :=
    inferInstanceAs ((CategoryTheory.Monoidal.equivalenceTransported
      (commModulesEquivalence X)).inverse.Monoidal)
  have h := congrArg (fun k ↦ (k.val.app V).hom
      (tensorSection (commStructureSheaf X) V
        ((unitIsoTensorUnit (J := smallEtaleTopology X)
          (𝒪 := commStructureSheaf X)).hom.val.app V r) x))
    (Functor.LaxMonoidal.left_unitality T A)
  simp only [← tensorHom_id, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have ht := tensorSection_naturality (commStructureSheaf X)
    (Functor.LaxMonoidal.ε T) (𝟙 (T.obj A)) V
    ((unitIsoTensorUnit (J := smallEtaleTopology X)
      (𝒪 := commStructureSheaf X)).hom.val.app V r) x
  have ht' := congrArg (fun s ↦ ((T.map (λ_ A).hom).val.app V).hom
    (((Functor.LaxMonoidal.μ T (𝟙_ X.Modules) A).val.app V).hom s)) ht
  exact ht'.symm.trans (h.symm.trans
    (tensorSection_leftUnitor (commStructureSheaf X) V r x))

/-- The transported right unitor on the original section pairing is scalar multiplication. -/
theorem moduleTensorSection_rightUnitor {X : AlgebraicSpace S} (A : X.Modules)
    (V : (smallEtaleSite X)ᵒᵖ) (r : (commStructureSheaf X).obj.obj V)
    (x : A.val.obj V) :
    ((ρ_ A).hom.val.app V).hom
      (RelativeProj.moduleTensorSection A (𝟙_ X.Modules) x
        ((structureModuleIsoTensorUnit X).hom.val.app V r)) = r • x := by
  let T := toCommModules X
  letI : T.Monoidal :=
    inferInstanceAs ((CategoryTheory.Monoidal.equivalenceTransported
      (commModulesEquivalence X)).inverse.Monoidal)
  have h := congrArg (fun k ↦ (k.val.app V).hom
      (tensorSection (commStructureSheaf X) V x
        ((unitIsoTensorUnit (J := smallEtaleTopology X)
          (𝒪 := commStructureSheaf X)).hom.val.app V r)))
    (Functor.LaxMonoidal.right_unitality T A)
  simp only [← id_tensorHom, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have ht := tensorSection_naturality (commStructureSheaf X)
    (𝟙 (T.obj A)) (Functor.LaxMonoidal.ε T) V x
    ((unitIsoTensorUnit (J := smallEtaleTopology X)
      (𝒪 := commStructureSheaf X)).hom.val.app V r)
  have ht' := congrArg (fun s ↦ ((T.map (ρ_ A).hom).val.app V).hom
    (((Functor.LaxMonoidal.μ T A (𝟙_ X.Modules)).val.app V).hom s)) ht
  exact ht'.symm.trans (h.symm.trans
    (tensorSection_rightUnitor (commStructureSheaf X) V x r))

/-- The original restriction unit map transports structure-module sections through the
specified coefficient map. -/
theorem restrictMonoidalUnitIso_inv_section {U : Over S}
    (V : U.left.Opensᵒᵖ) (r : U.left.sheaf.obj.obj V) :
    ofRestrictSection (𝟙_ (ofOver U).Modules)
      (((restrictMonoidalUnitIso U).inv.val.app V).hom
        ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)) =
      (structureModuleIsoTensorUnit (ofOver U)).hom.val.app
        (op (RestrictToScheme.siteObject U V.unop))
        (((RestrictToScheme.unitMap U).val.app V).hom r) := by
  have h := congrArg (fun f ↦ (f.val.app V).hom r)
    (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom_inv_id
  change (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).inv.val.app V
      ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r) = r at h
  change (structureModuleIsoTensorUnit (ofOver U)).hom.val.app _
    (((RestrictToScheme.unitMap U).val.app V).hom
      ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).inv.val.app V
        ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r))) = _
  rw [h]
  rfl


set_option maxRecDepth 4096 in
/-- Associativity of the original restriction tensor comparison on all modules. -/
theorem restrictTensorLax_associativity {U : Over S} (A B C : (ofOver U).Modules) :
    (restrictTensorLax A B ⊗ₘ 𝟙 ((restrictToScheme U).obj C)) ≫
        restrictTensorLax (A ⊗ B) C ≫ (restrictToScheme U).map (α_ A B C).hom =
      (α_ ((restrictToScheme U).obj A) ((restrictToScheme U).obj B)
        ((restrictToScheme U).obj C)).hom ≫
        (𝟙 ((restrictToScheme U).obj A) ⊗ₘ restrictTensorLax B C) ≫
          restrictTensorLax A (B ⊗ C) := by
  apply tensorSection_triple_hom_ext U.left.sheaf
  intro V x y z
  change ((((restrictToScheme U).map (α_ A B C).hom).val.app V).hom)
      (((restrictTensorLax (A ⊗ B) C).val.app V).hom
        (((restrictTensorLax A B ⊗ₘ 𝟙 ((restrictToScheme U).obj C)).val.app V).hom
          (tensorSection U.left.sheaf V (tensorSection U.left.sheaf V x y) z))) =
    ((restrictTensorLax A (B ⊗ C)).val.app V).hom
      (((𝟙 ((restrictToScheme U).obj A) ⊗ₘ restrictTensorLax B C).val.app V).hom
        (((α_ ((restrictToScheme U).obj A) ((restrictToScheme U).obj B)
          ((restrictToScheme U).obj C)).hom.val.app V).hom
          (tensorSection U.left.sheaf V (tensorSection U.left.sheaf V x y) z)))
  have hL := tensorSection_naturality U.left.sheaf (restrictTensorLax A B)
    (𝟙 ((restrictToScheme U).obj C)) V (tensorSection U.left.sheaf V x y) z
  have hα := tensorSection_assoc U.left.sheaf V x y z
  have hR := tensorSection_naturality U.left.sheaf (𝟙 ((restrictToScheme U).obj A))
    (restrictTensorLax B C) V x (tensorSection U.left.sheaf V y z)
  let ab := (restrictTensorBilinear A B).app V x y
  let bc := (restrictTensorBilinear B C).app V y z
  have hAB := restrictTensorLax_tensorSection A B V x y
  have hBC := restrictTensorLax_tensorSection B C V y z
  have hABC := restrictTensorLax_tensorSection (A ⊗ B) C V ab z
  have hA := restrictTensorLax_tensorSection A (B ⊗ C) V x bc
  rw [hL, hα, hR, hAB, hBC]
  change ((((restrictToScheme U).map (α_ A B C).hom).val.app V).hom)
      (((restrictTensorLax (A ⊗ B) C).val.app V).hom
        (tensorSection U.left.sheaf V ab z)) =
    ((restrictTensorLax A (B ⊗ C)).val.app V).hom
      (tensorSection U.left.sheaf V x bc)
  rw [hABC, hA]
  exact congrArg (fun s ↦ toRestrictSection (A ⊗ (B ⊗ C))
    (RelativeProj.ofCommSection (A ⊗ (B ⊗ C)) s))
    (commTensorSection_assoc A B C (op (RestrictToScheme.siteObject U V.unop))
      (RelativeProj.asCommSection A (ofRestrictSection A x))
      (RelativeProj.asCommSection B (ofRestrictSection B y))
      (RelativeProj.asCommSection C (ofRestrictSection C z)))

/-- Left unitality of the original restriction unit and tensor comparisons. -/
theorem restrictTensorLax_leftUnitor {U : Over S} (A : (ofOver U).Modules) :
    (λ_ ((restrictToScheme U).obj A)).hom =
      ((restrictMonoidalUnitIso U).inv ⊗ₘ 𝟙 ((restrictToScheme U).obj A)) ≫
        restrictTensorLax (𝟙_ (ofOver U).Modules) A ≫
          (restrictToScheme U).map (λ_ A).hom := by
  apply tensorSection_hom_ext U.left.sheaf
  intro V t x
  let e := (SheafOfModules.evaluation U.left.ringCatSheaf V).mapIso
    (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 t
  change (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r = t at hr
  rw [← hr]
  change ((λ_ ((restrictToScheme U).obj A)).hom.val.app V).hom
      (tensorSection U.left.sheaf V ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r) (x)) =
    ((((restrictToScheme U).map (λ_ A).hom).val.app V).hom)
      (((restrictTensorLax (𝟙_ (ofOver U).Modules) A).val.app V).hom
        ((((restrictMonoidalUnitIso U).inv ⊗ₘ 𝟙 ((restrictToScheme U).obj A)).val.app V).hom
          (tensorSection U.left.sheaf V ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r) (x))))
  have hunit := tensorSection_leftUnitor U.left.sheaf V r x
  have ht := tensorSection_naturality U.left.sheaf
    ((restrictMonoidalUnitIso U).inv) (𝟙 ((restrictToScheme U).obj A)) V ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r) (x)
  have hlax := restrictTensorLax_tensorSection (𝟙_ (ofOver U).Modules) A V (((restrictMonoidalUnitIso U).inv.val.app V).hom ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)) x
  have hsection := restrictMonoidalUnitIso_inv_section V r
  change ((λ_ ((restrictToScheme U).obj A)).hom.val.app V).hom
      (tensorSection U.left.sheaf V ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r) x) = r • x at hunit
  rw [hunit, ht]
  change r • x = ((((restrictToScheme U).map (λ_ A).hom).val.app V).hom)
    (((restrictTensorLax (𝟙_ (ofOver U).Modules) A).val.app V).hom
      (tensorSection U.left.sheaf V (((restrictMonoidalUnitIso U).inv.val.app V).hom ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)) x))
  rw [hlax, hsection]
  have h := moduleTensorSection_leftUnitor A
    (op (RestrictToScheme.siteObject U V.unop))
    (((RestrictToScheme.unitMap U).val.app V).hom r) (ofRestrictSection A x)
  exact (congrArg (toRestrictSection A) h).symm

/-- Right unitality of the original restriction unit and tensor comparisons. -/
theorem restrictTensorLax_rightUnitor {U : Over S} (A : (ofOver U).Modules) :
    (ρ_ ((restrictToScheme U).obj A)).hom =
      (𝟙 ((restrictToScheme U).obj A) ⊗ₘ (restrictMonoidalUnitIso U).inv) ≫
        restrictTensorLax A (𝟙_ (ofOver U).Modules) ≫
          (restrictToScheme U).map (ρ_ A).hom := by
  apply tensorSection_hom_ext U.left.sheaf
  intro V x t
  let e := (SheafOfModules.evaluation U.left.ringCatSheaf V).mapIso
    (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace)
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 t
  change (RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r = t at hr
  rw [← hr]
  change ((ρ_ ((restrictToScheme U).obj A)).hom.val.app V).hom
      (tensorSection U.left.sheaf V (x) ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)) =
    ((((restrictToScheme U).map (ρ_ A).hom).val.app V).hom)
      (((restrictTensorLax A (𝟙_ (ofOver U).Modules)).val.app V).hom
        (((𝟙 ((restrictToScheme U).obj A) ⊗ₘ (restrictMonoidalUnitIso U).inv).val.app V).hom
          (tensorSection U.left.sheaf V (x) ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r))))
  have hunit := tensorSection_rightUnitor U.left.sheaf V x r
  have ht := tensorSection_naturality U.left.sheaf
    (𝟙 ((restrictToScheme U).obj A)) ((restrictMonoidalUnitIso U).inv) V (x) ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)
  have hlax := restrictTensorLax_tensorSection A (𝟙_ (ofOver U).Modules) V x (((restrictMonoidalUnitIso U).inv.val.app V).hom ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r))
  have hsection := restrictMonoidalUnitIso_inv_section V r
  change ((ρ_ ((restrictToScheme U).obj A)).hom.val.app V).hom
      (tensorSection U.left.sheaf V x ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r)) = r • x at hunit
  rw [hunit, ht]
  change r • x = ((((restrictToScheme U).map (ρ_ A).hom).val.app V).hom)
    (((restrictTensorLax A (𝟙_ (ofOver U).Modules)).val.app V).hom
      (tensorSection U.left.sheaf V x (((restrictMonoidalUnitIso U).inv.val.app V).hom ((RingedSpace.unitIsoTensorUnit U.left.toRingedSpace).hom.val.app V r))))
  rw [hlax, hsection]
  have h := moduleTensorSection_rightUnitor A
    (op (RestrictToScheme.siteObject U V.unop))
    (((RestrictToScheme.unitMap U).val.app V).hom r) (ofRestrictSection A x)
  exact (congrArg (toRestrictSection A) h).symm

end TensorUnitLaws

/-- The image pairing of an invertible module under restriction to the underlying scheme. -/
@[implicit_reducible]
def restrictImagePairing {U : Over S} (L : (ofOver U).Modules) [isInvertibleObject L] :
    ExactPairing ((restrictToScheme U).obj L)
      ((restrictToScheme U).obj (inverse L)) where
  coevaluation' :=
    (restrictMonoidalUnitIso U).inv ≫
      (restrictToScheme U).map (exactPairing L).coevaluation' ≫
        restrictTensorOplax L (inverse L)
  evaluation' :=
    restrictTensorLax (inverse L) L ≫
      (restrictToScheme U).map (exactPairing L).evaluation' ≫
        (restrictMonoidalUnitIso U).hom
  coevaluation_evaluation' := sorry
  evaluation_coevaluation' := sorry

/-- Restriction of a chosen tensor inverse compared with the chosen inverse of the restriction. -/
def restrictInverseComparison {U : Over S} (L : (ofOver U).Modules)
    [isInvertibleObject L]
    [isInvertibleObject ((restrictToScheme U).obj L)] :
    (restrictToScheme U).obj (inverse L) ⟶ inverse ((restrictToScheme U).obj L) :=
  (rightDualIso (restrictImagePairing L)
      (exactPairing ((restrictToScheme U).obj L))).hom

/-- The restriction comparison of chosen inverses is an isomorphism. -/
instance instIsIso_restrictInverseComparison {U : Over S} (L : (ofOver U).Modules)
    [isInvertibleObject L]
    [isInvertibleObject ((restrictToScheme U).obj L)] :
    IsIso (restrictInverseComparison L) := by
  dsimp only [restrictInverseComparison]
  infer_instance

/-! ### Sections on different étale charts

Top-open coordinates are transported through the actual top-open isomorphism.
Consequently restriction below is the map of the original module presheaf,
including when the two represented schemes are different.
-/



end AlgebraicGeometry.AlgebraicSpace.Modules
