module

public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.ArtinRees
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.GlobalSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Ideal-power Hom colimits and restriction

This file constructs the canonical comparison from the colimit of morphisms out of ideal
powers of a module to morphisms between the restrictions to the complement of the ideal
support.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The additive group of module morphisms from `I^n𝒢` to `ℱ`. -/
noncomputable def idealPowerProductHomStage
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of ((idealPowerProductSubobject I 𝒢 n : X.Modules) ⟶ ℱ)

/-- Precomposition with `I^(n+1)𝒢 ⟶ I^n𝒢` gives the transition between Hom stages. -/
noncomputable def idealPowerProductHomTransition
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) (n : ℕ) :
    idealPowerProductHomStage I 𝒢 ℱ n ⟶
      idealPowerProductHomStage I 𝒢 ℱ (n + 1) :=
  AddCommGrpCat.ofHom
    (Preadditive.leftComp ℱ
      (Subobject.ofLE
        (idealPowerProductSubobject I 𝒢 (n + 1))
        (idealPowerProductSubobject I 𝒢 n)
        (IdealPowerProduct.antitone I 𝒢 n)))

/-- The sequential additive-group diagram `n ↦ Hom(I^n𝒢, ℱ)`. -/
noncomputable def idealPowerProductHomDiagram
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (idealPowerProductHomTransition I 𝒢 ℱ)

set_option maxHeartbeats 800000 in
/-- Tensor a section with the unit of the ideal power on the complement, then use
its specified factorization through the image of ideal multiplication. -/
noncomputable def idealPowerProductComplementLiftApp
    (I : X.IdealSheafData) (𝒢 : X.Modules) (n : ℕ)
    (V : X.Opens) (hV : V ≤ I.openComplement) :
    𝒢.val.obj (Opposite.op V) →ₗ[Γ(X, V)]
      (idealPowerProductSubobject I 𝒢 n : X.Modules).val.obj (Opposite.op V) :=
  let t := (Subobject.underlyingIso (𝟙 𝒢)).inv
  let f := SheafOfModules.RingedSite.IdealSheaf.action (I ^ n).toSubobject
    ((⊤ : Subobject 𝒢) : X.Modules) ≫ (⊤ : Subobject 𝒢).arrow
  let e := (idealSheafPowerModule I n).presheaf.map
    (CategoryTheory.homOfLE hV).op (idealSheafPowerComplementUnit I n)
  ((factorThruImageSubobject f).val.app (Opposite.op V)).hom.comp
    ((SheafOfModules.RingedSite.tensorSectionRight X.𝒪 (Opposite.op V) e).comp
      (t.val.app (Opposite.op V)).hom)

open CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct
open SheafOfModules.RingedSite

section ComplementTensorComputation

set_option backward.isDefEq.respectTransparency false

private theorem idealPowerProduct_tensorUnitComparison {X : Scheme.{u}} (M : X.Modules) :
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


private theorem idealPowerProduct_complementUnitArrow {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) :
    (idealSheafPowerSubobject I n).arrow.val.app (op I.openComplement)
      (idealSheafPowerComplementUnit I n) = (1 : Γ(X, I.openComplement)) := by
  exact idealSheafPowerComplementUnit_arrow I n

private theorem idealPowerProduct_sheafifyEvaluation {X : Scheme.{u}} (M : X.Modules)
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

private theorem idealPowerProduct_tensorUnitApply {X : Scheme.{u}} (M : X.Modules) (V : X.Opens)
    (r : Γ(X, V)) (x : M.val.obj (op V)) :
    (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom.val.app
      (op V) (tensorSection X.𝒪 (op V) r x) = r • x := by
  change ((ModuleSheafification.tensorObjIso X.𝒪
    (SheafOfModules.unit X.ringCatSheaf) M).inv ≫
      (SheafOfModules.RingedSite.unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom).val.app
      (op V) ((moduleSheafificationUnitToVal X.𝒪 _).app (op V) (r ⊗ₜ x)) = _
  rw [idealPowerProduct_tensorUnitComparison]
  change (moduleSheafificationUnitToVal X.𝒪 _ ≫
    ((moduleSheafification X.𝒪).map (λ_ M.val).hom).val ≫
      (moduleSheafificationValIso X.𝒪 M).hom.val).app (op V) (r ⊗ₜ x) = _
  rw [idealPowerProduct_sheafifyEvaluation]
  rfl

end ComplementTensorComputation

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication sends the explicit lift `1 ⊗ x` back to `x`. -/
theorem idealPowerProductComplementLiftApp_arrow
    (I : X.IdealSheafData) (𝒢 : X.Modules) (n : ℕ)
    (V : X.Opens) (hV : V ≤ I.openComplement) (x : 𝒢.val.obj (Opposite.op V)) :
    (idealPowerProductSubobject I 𝒢 n).arrow.val.app (Opposite.op V)
      (idealPowerProductComplementLiftApp I 𝒢 n V hV x) = x := by
  let M : X.Modules := (⊤ : Subobject 𝒢)
  let t := (Subobject.underlyingIso (𝟙 𝒢)).inv.val.app (op V) x
  let e := (idealSheafPowerModule I n).presheaf.map
    (homOfLE hV).op (idealSheafPowerComplementUnit I n)
  let f := IdealSheaf.action (I ^ n).toSubobject M ≫ (⊤ : Subobject 𝒢).arrow
  change ((factorThruImageSubobject f ≫ (imageSubobject f).arrow).val.app (op V))
    (tensorSection X.𝒪 (op V) e t) = x
  rw [imageSubobject_arrow_comp]
  change (⊤ : Subobject 𝒢).arrow.val.app (op V)
    ((unitIsoTensorUnit (𝒪 := X.𝒪) ▷ᵢ M ≪≫ λ_ M).hom.val.app (op V)
      (((I ^ n).toSubobject.arrow ▷ M).val.app (op V)
        (tensorSection X.𝒪 (op V) e t))) = x
  have ht := tensorSection_naturality X.𝒪 (I ^ n).toSubobject.arrow (𝟙 M) (op V) e t
  simp only [tensorHom_id] at ht
  erw [ht]
  have he : (I ^ n).toSubobject.arrow.val.app (op V) e = (1 : Γ(X, V)) := by
    dsimp only [e]
    erw [PresheafOfModules.naturality_apply]
    erw [idealPowerProduct_complementUnitArrow]
    exact (X.presheaf.map (homOfLE hV).op).hom.map_one
  erw [he, idealPowerProduct_tensorUnitApply, one_smul]
  change (((Subobject.underlyingIso (𝟙 𝒢)).inv ≫
    (Subobject.mk (𝟙 𝒢)).arrow).val.app (op V)) x = x
  rw [Subobject.underlyingIso_arrow]
  rfl

/-- The explicit unit-tensor lift commutes with restriction of local sections. -/
theorem idealPowerProductComplementLiftApp_naturality
    (I : X.IdealSheafData) (𝒢 : X.Modules) (n : ℕ)
    {V W : X.Opens} (i : V ⟶ W) (hW : W ≤ I.openComplement)
    (x : 𝒢.val.obj (Opposite.op W)) :
    (idealPowerProductSubobject I 𝒢 n : X.Modules).presheaf.map i.op
        (idealPowerProductComplementLiftApp I 𝒢 n W hW x) =
      idealPowerProductComplementLiftApp I 𝒢 n V ((leOfHom i).trans hW)
        (𝒢.presheaf.map i.op x) := by
  let a := (idealPowerProductSubobject I 𝒢 n).arrow
  haveI : Mono a := inferInstanceAs (Mono (idealPowerProductSubobject I 𝒢 n).arrow)
  have hmap : Mono ((toPresheaf X).map a) := inferInstance
  have happ : Mono (((toPresheaf X).map a).app (Opposite.op V)) :=
    (NatTrans.mono_iff_mono_app ((toPresheaf X).map a)).mp hmap (Opposite.op V)
  apply (AddCommGrpCat.mono_iff_injective
    (((toPresheaf X).map a).app (Opposite.op V))).mp happ
  change a.val.app (Opposite.op V)
      ((idealPowerProductSubobject I 𝒢 n : X.Modules).val.map i.op
        (idealPowerProductComplementLiftApp I 𝒢 n W hW x)) =
    a.val.app (Opposite.op V)
      (idealPowerProductComplementLiftApp I 𝒢 n V _ (𝒢.presheaf.map i.op x))
  rw [PresheafOfModules.naturality_apply]
  simp only [a, idealPowerProductComplementLiftApp_arrow]
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the restricted ideal-power inclusion, constructed by `1 ⊗ x`.
No invertibility or existence assertion is used to select its values. -/
noncomputable def idealPowerProductComplementLift
    (I : X.IdealSheafData) (𝒢 : X.Modules) (n : ℕ) :
    (restrictFunctor I.openComplement.ι).obj 𝒢 ⟶
      (restrictFunctor I.openComplement.ι).obj (idealPowerProductSubobject I 𝒢 n) where
  val :=
    { app := fun U ↦
        (ModuleCat.restrictScalars (I.openComplement.ι.appIso U.unop).inv.hom).map
          (ModuleCat.ofHom (R := Γ(X, I.openComplement.ι ''ᵁ U.unop))
            (X := 𝒢.val.obj (Opposite.op (I.openComplement.ι ''ᵁ U.unop)))
            (Y := (idealPowerProductSubobject I 𝒢 n : X.Modules).val.obj
              (Opposite.op (I.openComplement.ι ''ᵁ U.unop)))
            (idealPowerProductComplementLiftApp I 𝒢 n _
              (by simpa using I.openComplement.ι.image_le_opensRange U.unop)))
      naturality := by
        intro U V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (idealPowerProductComplementLiftApp_naturality I 𝒢 n
          (I.openComplement.ι.opensFunctor.map i.unop) _ x).symm }

set_option maxHeartbeats 1600000 in
/-- The explicit lift is a section of the restricted ideal-power inclusion. -/
@[reassoc (attr := simp)]
theorem idealPowerProductComplementLift_arrow
    (I : X.IdealSheafData) (𝒢 : X.Modules) (n : ℕ) :
    idealPowerProductComplementLift I 𝒢 n ≫
      (restrictFunctor I.openComplement.ι).map
        (idealPowerProductSubobject I 𝒢 n).arrow = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  ext U x
  exact idealPowerProductComplementLiftApp_arrow I 𝒢 n _ _ x

set_option maxHeartbeats 1600000 in
/-- On the complement, the inclusion is invertible with the displayed unit-tensor lift. -/
noncomputable instance idealPowerProductSubobject_restrictArrow_isIso (I : X.IdealSheafData)
    (𝒢 : X.Modules) (n : ℕ) :
    IsIso
      ((restrictFunctor I.openComplement.ι).map
        (idealPowerProductSubobject I 𝒢 n).arrow) := by
  let f := (restrictFunctor I.openComplement.ι).map
    (idealPowerProductSubobject I 𝒢 n).arrow
  have hf : idealPowerProductComplementLift I 𝒢 n ≫ f = 𝟙 _ :=
    idealPowerProductComplementLift_arrow I 𝒢 n
  have hleft : f ≫ idealPowerProductComplementLift I 𝒢 n = 𝟙 _ := by
    apply SheafOfModules.hom_ext
    ext U x
    let V := I.openComplement.ι ''ᵁ U.unop
    let a := (idealPowerProductSubobject I 𝒢 n).arrow
    haveI : Mono a := inferInstanceAs (Mono (idealPowerProductSubobject I 𝒢 n).arrow)
    have hmap : Mono ((toPresheaf X).map a) := inferInstance
    have happ : Mono (((toPresheaf X).map a).app (Opposite.op V)) :=
      (NatTrans.mono_iff_mono_app ((toPresheaf X).map a)).mp hmap (Opposite.op V)
    apply (AddCommGrpCat.mono_iff_injective
      (((toPresheaf X).map a).app (Opposite.op V))).mp happ
    exact idealPowerProductComplementLiftApp_arrow I 𝒢 n V _ _
  exact ⟨⟨idealPowerProductComplementLift I 𝒢 n, hleft, hf⟩⟩

/-- A morphism `I^n𝒢 ⟶ ℱ` restricts canonically to a morphism `𝒢|_U ⟶ ℱ|_U` on the
complement `U` of the ideal support. -/
noncomputable def idealPowerProductHomToRestrictionStageMap
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) (n : ℕ) :
    idealPowerProductHomStage I 𝒢 ℱ n ⟶
      AddCommGrpCat.of
        (((restrictFunctor I.openComplement.ι).obj 𝒢) ⟶
          ((restrictFunctor I.openComplement.ι).obj ℱ)) :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦
        idealPowerProductComplementLift I 𝒢 n ≫
            (restrictFunctor I.openComplement.ι).map φ
      map_zero' := by simp
      map_add' := by
        intro φ ψ
        rfl }

/-- Restriction to the complement is compatible with the successor transition on ideal-power
Hom stages. -/
theorem idealPowerProductHomToRestrictionStageMap_naturality
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) (n : ℕ) :
    idealPowerProductHomTransition I 𝒢 ℱ n ≫
        idealPowerProductHomToRestrictionStageMap I 𝒢 ℱ (n + 1) =
      idealPowerProductHomToRestrictionStageMap I 𝒢 ℱ n := sorry

/-- The canonical additive comparison from `colim_n Hom(I^n𝒢, ℱ)` to
`Hom(𝒢|_U, ℱ|_U)` on the complement `U` of the ideal support. -/
@[stacks 02O8 "ideal-power Hom colimit comparison with restriction"]
noncomputable def idealPowerProductHomColimitToRestriction
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) :
    colimit (idealPowerProductHomDiagram I 𝒢 ℱ) ⟶
      AddCommGrpCat.of
        (((restrictFunctor I.openComplement.ι).obj 𝒢) ⟶
          ((restrictFunctor I.openComplement.ι).obj ℱ)) :=
  Functor.ofSequence.colimitDesc
    (idealPowerProductHomTransition I 𝒢 ℱ)
    (idealPowerProductHomToRestrictionStageMap I 𝒢 ℱ)
    (idealPowerProductHomToRestrictionStageMap_naturality I 𝒢 ℱ)

/-- The colimit comparison restricts to its defining restriction map on every Hom stage. -/
@[reassoc]
theorem idealPowerProductHomColimitToRestriction_ι
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules) (n : ℕ) :
    colimit.ι (idealPowerProductHomDiagram I 𝒢 ℱ) n ≫
        idealPowerProductHomColimitToRestriction I 𝒢 ℱ =
      idealPowerProductHomToRestrictionStageMap I 𝒢 ℱ n := sorry

/-- For a coherent module `𝒢` on a Noetherian scheme and a quasi-coherent module `ℱ`, the
canonical ideal-power Hom comparison to the support complement is an isomorphism. -/
@[stacks 02O8 "ideal-power Hom comparison is an isomorphism"]
noncomputable instance idealPowerProductHomColimitToRestriction_isIso [IsNoetherian X]
    (I : X.IdealSheafData) (𝒢 ℱ : X.Modules)
    [𝒢.IsCoherent] [ℱ.IsQuasicoherent] :
    IsIso (idealPowerProductHomColimitToRestriction I 𝒢 ℱ) := sorry

/-- On a Noetherian scheme, the canonical ideal-power Hom comparison to sections on the
support complement is an isomorphism for every quasi-coherent module. -/
@[stacks 02O8 "ideal-sheaf Hom colimit computes complement sections"]
noncomputable instance idealSheafPowerHomColimitToComplementSections_isIso_of_isNoetherian [IsNoetherian X]
    (I : X.IdealSheafData) (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (idealSheafPowerHomColimitToComplementSections I ℱ) := sorry

end AlgebraicGeometry.Scheme.Modules
