module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricAlgebra.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Graded
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.DegreeOne
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Total
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Symmetric algebras of quasi-coherent module sheaves

This file packages the symmetric algebra of a quasi-coherent module sheaf as an explicit
quasi-coherent algebra over the structure sheaf of a scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {S : Scheme.{u}} (ℱ : S.Modules) [ℱ.IsQuasicoherent]

/-- The commutative-ring sheaf obtained by sheafifying the sectionwise symmetric-algebra
presheaf of `ℱ`. -/
noncomputable abbrev sheaf :
    CategoryTheory.Sheaf (Opens.grothendieckTopology S) CommRingCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology S) CommRingCat.{u}).obj
    (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)

/-- The canonical structure map from `𝒪_S` to the symmetric-algebra sheaf of `ℱ`. -/
noncomputable abbrev structureMap : S.sheaf ⟶ sheaf ℱ :=
  Sheaf.homEquiv.symm
    (PresheafOfModules.SymmetricAlgebra.commRingUnit S.presheaf ℱ.val ≫
      toSheafify (Opens.grothendieckTopology S)
        (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val))

/-- The symmetric-algebra sheaf of `ℱ`, regarded as an algebra object under `𝒪_S`. -/
noncomputable def under : Under S.sheaf :=
  Under.mk (structureMap ℱ)

/-- The `𝒪_S`-module underlying the symmetric-algebra object `under ℱ`. -/
noncomputable abbrev underlyingModule : S.Modules :=
  (SheafOfModules.RingedSite.restrictionAlong (under ℱ).hom).obj
    (SheafOfModules.RingedSite.unitModule (Opens.grothendieckTopology S) (under ℱ).right)

/-- The module underlying the explicit symmetric-algebra object is the canonical symmetric
algebra sheaf `Symm(ℱ)`. -/
theorem underlyingModule_eq : underlyingModule ℱ = Symm(ℱ) := sorry

/-- The module underlying the symmetric-algebra object of a quasi-coherent module is
quasi-coherent. -/
theorem underlyingModule_isQuasicoherent : (underlyingModule ℱ).IsQuasicoherent := by
  rw [underlyingModule_eq ℱ]
  exact SheafOfModules.RingedSite.SymmetricAlgebra.isQuasicoherent ℱ

/-- The symmetric algebra of `ℱ` as a quasi-coherent `𝒪_S`-algebra. -/
noncomputable def qcAlgebra : S.QcAlgebraUnder :=
  ⟨under ℱ, underlyingModule_isQuasicoherent ℱ⟩

/-- The actual ring-sheafification unit, bundled as a linear map over the structure ring. -/
noncomputable def sectionUnitApp (U : (Opens S)ᵒᵖ) :
    (RingedSpace.SymmetricAlg.presheaf ℱ).obj U ⟶ (underlyingModule ℱ).val.obj U := by
  refine ConcreteCategory.ofHom (C := ModuleCat (S.presheaf.obj U))
    (X := (RingedSpace.SymmetricAlg.presheaf ℱ).obj U)
    (Y := (underlyingModule ℱ).val.obj U) {
      toFun := fun a ↦ ((toSheafify (Opens.grothendieckTopology S)
        (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app U).hom a
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := ?_ }
  intro r a
  change ((toSheafify (Opens.grothendieckTopology S)
    (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app U).hom
      ((fun (b c : _root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) ↦ b * c)
        (algebraMap (S.presheaf.obj U)
          (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) a) = _
  exact map_mul _ _ _
/-- The linearized sheafification unit commutes with restriction. -/
theorem sectionUnitApp_naturality {U V : (Opens S)ᵒᵖ} (f : U ⟶ V) :
    (RingedSpace.SymmetricAlg.presheaf ℱ).map f ≫
      (ModuleCat.restrictScalars (S.presheaf.map f).hom).map (sectionUnitApp ℱ V) =
    sectionUnitApp ℱ U ≫ (underlyingModule ℱ).val.map f := by
  ext x
  change ((toSheafify (Opens.grothendieckTopology S)
    (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app V).hom
      (PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f x) =
    ((sheaf ℱ).obj.map f).hom
      (((toSheafify (Opens.grothendieckTopology S)
        (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app U).hom x)
  exact congrArg (fun f ↦ f.hom x)
    ((toSheafify (Opens.grothendieckTopology S)
      (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).naturality f)
/-- The actual sheafification unit as a map of module presheaves. -/
noncomputable def sectionUnit :
    RingedSpace.SymmetricAlg.presheaf ℱ ⟶ (underlyingModule ℱ).val where
  app := sectionUnitApp ℱ
  naturality := sectionUnitApp_naturality ℱ
/-- The canonical forward comparison to the existing ring-sheaf owner, obtained by the
universal property of module sheafification. No equality transport or inverse is used. -/
noncomputable def moduleComparison : Symm(ℱ) ⟶ underlyingModule ℱ :=
  (moduleSheafificationHomEquiv S.sheaf (RingedSpace.SymmetricAlg.presheaf ℱ)
    (underlyingModule ℱ)).symm (sectionUnit ℱ)

/-- The forward comparison restricts along the module-sheafification unit to the actual
ring-sheafification unit. -/
theorem moduleComparison_unit :
    moduleSheafificationUnitToVal S.sheaf (RingedSpace.SymmetricAlg.presheaf ℱ) ≫
      (moduleComparison ℱ).val = sectionUnit ℱ := by
  have h := (moduleSheafificationHomEquiv S.sheaf
    (RingedSpace.SymmetricAlg.presheaf ℱ) (underlyingModule ℱ)).apply_symm_apply
      (sectionUnit ℱ)
  exact h

/-- Homogeneous pieces from the existing symmetric-power owner. -/
noncomputable abbrev degreePiece (n : ℕ) : S.Modules :=
  RingedSpace.SymmetricPower.sheaf ℱ n

/-- The product of degree-one generators, including the empty product in degree zero. -/
noncomputable def degreeProduct (n : ℕ) (U : (Opens S)ᵒᵖ) :
    MultilinearMap (S.presheaf.obj U)
      (fun _ : SymmetricPower.UFin n ↦ ℱ.val.obj U)
      (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) :=
  (MultilinearMap.mkPiAlgebra (S.presheaf.obj U) (SymmetricPower.UFin n)
    (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U))).compLinearMap
      (fun _ ↦ _root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U))

/-- Products of generators are permutation invariant. -/
theorem degreeProduct_invariant (n : ℕ) (U : (Opens S)ᵒᵖ) :
    SymmetricPower.IsInvariant (degreeProduct ℱ n U) := by
  intro e x
  exact Equiv.prod_comp e (fun i ↦ _root_.SymmetricAlgebra.ι (S.presheaf.obj U)
    (ℱ.val.obj U) (x i))

/-- The sectionwise homogeneous inclusion, constructed by the symmetric tensor quotient lift. -/
noncomputable def degreeInclusionApp (n : ℕ) (U : (Opens S)ᵒᵖ) :
    (RingedSpace.SymmetricPower.presheaf ℱ n).obj U ⟶
      (RingedSpace.SymmetricAlg.presheaf ℱ).obj U :=
  ModuleCat.ofHom (SymmetricPower.lift (degreeProduct ℱ n U)
    (degreeProduct_invariant ℱ n U))

/-- A pure symmetric tensor maps to the product of its generators. -/
theorem degreeInclusionApp_mk (n : ℕ) (U : (Opens S)ᵒᵖ)
    (x : SymmetricPower.UFin n → ℱ.val.obj U) :
    degreeInclusionApp ℱ n U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x) =
      ∏ i, _root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) (x i) := by
  change SymmetricPower.lift (degreeProduct ℱ n U) (degreeProduct_invariant ℱ n U)
    (SymmetricPower.tprod (S.presheaf.obj U) x) = _
  exact SymmetricPower.lift_tprod _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous inclusions commute with restriction. -/
theorem degreeInclusionApp_naturality (n : ℕ) {U V : (Opens S)ᵒᵖ} (f : U ⟶ V) :
    (RingedSpace.SymmetricPower.presheaf ℱ n).map f ≫
        (ModuleCat.restrictScalars (S.presheaf.map f).hom).map
          (degreeInclusionApp ℱ n V) =
      degreeInclusionApp ℱ n U ≫ (RingedSpace.SymmetricAlg.presheaf ℱ).map f := by
  apply ModuleCat.hom_ext
  apply SymmetricPower.linearMap_ext (R := S.presheaf.obj U)
    (M := ℱ.val.obj U) (ι := SymmetricPower.UFin n)
  intro x
  change degreeInclusionApp ℱ n V
      (PresheafOfModules.SymmetricPower.map S.presheaf ℱ.val n f
        (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) =
    PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f
      (degreeInclusionApp ℱ n U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x))
  rw [PresheafOfModules.SymmetricPower.map_mk, degreeInclusionApp_mk,
    degreeInclusionApp_mk, map_prod]
  change (∏ i, _root_.SymmetricAlgebra.ι (S.presheaf.obj V) (ℱ.val.obj V)
      ((ℱ.val.map f).hom (x i))) =
    ∏ i, PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f
      (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) (x i))
  apply Finset.prod_congr rfl
  intro i _
  exact (ModuleCat.symmetricAlgebra.mapRestrictScalars_ι
    (S.presheaf.map f).hom (ℱ.val.map f) (x i)).symm

/-- The presheaf inclusion defined by products of generators. -/
noncomputable def degreeInclusionPresheaf (n : ℕ) :
    RingedSpace.SymmetricPower.presheaf ℱ n ⟶ RingedSpace.SymmetricAlg.presheaf ℱ where
  app := degreeInclusionApp ℱ n
  naturality := degreeInclusionApp_naturality ℱ n

/-- Inclusion into the existing quasi-coherent algebra through the actual forward
sheafification comparison. -/
noncomputable def degreePieceToUnderlying (n : ℕ) :
    degreePiece ℱ n ⟶ QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) :=
  (moduleSheafification S.sheaf).map (degreeInclusionPresheaf ℱ n) ≫
    moduleComparison ℱ

set_option backward.isDefEq.respectTransparency false in
/-- The homogeneous inclusion commutes with the module- and ring-sheafification units. -/
theorem degreePieceToUnderlying_unit (n : ℕ) :
    moduleSheafificationUnitToVal S.sheaf (RingedSpace.SymmetricPower.presheaf ℱ n) ≫
        (degreePieceToUnderlying ℱ n).val =
      degreeInclusionPresheaf ℱ n ≫ sectionUnit ℱ := by
  change moduleSheafificationUnitToVal S.sheaf _ ≫
      ((moduleSheafification S.sheaf).map (degreeInclusionPresheaf ℱ n)).val ≫
      (moduleComparison ℱ).val = _
  have h := (moduleSheafificationUnit S.sheaf).naturality
    (degreeInclusionPresheaf ℱ n)
  ext U x
  have hh := congrArg (fun f => f.app U x) h
  change (moduleComparison ℱ).val.app U
    (((moduleSheafification S.sheaf).map (degreeInclusionPresheaf ℱ n)).val.app U
      ((moduleSheafificationUnitToVal S.sheaf _).app U x)) = _
  change (moduleSheafificationUnitToVal S.sheaf
      (RingedSpace.SymmetricAlg.presheaf ℱ)).app U
        ((degreeInclusionPresheaf ℱ n).app U x) =
    ((moduleSheafification S.sheaf).map (degreeInclusionPresheaf ℱ n)).val.app U
      ((moduleSheafificationUnitToVal S.sheaf
        (RingedSpace.SymmetricPower.presheaf ℱ n)).app U x) at hh
  rw (config := { transparency := .all }) [← hh]
  exact congrArg (fun f => f.app U ((degreeInclusionPresheaf ℱ n).app U x))
    (moduleComparison_unit ℱ)

set_option backward.isDefEq.respectTransparency false in
/-- A sheafified pure symmetric tensor is included as the product of its generators. -/
theorem degreePieceToUnderlying_unit_mk (n : ℕ) (U : (Opens S)ᵒᵖ)
    (x : SymmetricPower.UFin n → ℱ.val.obj U) :
    ((degreePieceToUnderlying ℱ n).val.app U).hom
        ((moduleSheafificationUnitToVal S.sheaf
          (RingedSpace.SymmetricPower.presheaf ℱ n)).app U
            (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) =
      (sectionUnitApp ℱ U).hom
        (show _root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U) from
          ∏ i : SymmetricPower.UFin n,
            _root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) (x i)) := by
  have h := congrArg
    (fun f => f.app U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x))
    (degreePieceToUnderlying_unit ℱ n)
  change (degreePieceToUnderlying ℱ n).val.app U
      ((moduleSheafificationUnitToVal S.sheaf
        (RingedSpace.SymmetricPower.presheaf ℱ n)).app U
          (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) =
    sectionUnitApp ℱ U
      (degreeInclusionApp ℱ n U (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x)) at h
  simpa only [degreeInclusionApp_mk] using h

/-- The specified comparison from the sheaf coproduct to the existing symmetric algebra.
The domain is a coproduct of sheaves, not a sectionwise direct sum. -/
noncomputable def sumToUnderlying :
    (∐ degreePiece ℱ) ⟶ QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) :=
  Sigma.desc (degreePieceToUnderlying ℱ)

/-- The canonical total algebra of the existing symmetric-power grading. -/
noncomputable def degreeSumAlgebra : Under S.sheaf :=
  letI := SheafOfModules.RingedSite.SymmetricPower.graded_isCommutative S.sheaf ℱ
  GradedAlgebraSheaf.totalAlgebra S.sheaf
    (SheafOfModules.RingedSite.SymmetricPower.graded S.sheaf ℱ)

/-- The total-algebra owner's displayed identity maps identify its module with the coproduct. -/
noncomputable def degreeSumUnderlyingIso :
    (∐ degreePiece ℱ) ≅
      (restrictionAlong (degreeSumAlgebra ℱ).hom).obj
        (unitModule (Opens.grothendieckTopology S) (degreeSumAlgebra ℱ).right) :=
  letI := SheafOfModules.RingedSite.SymmetricPower.graded_isCommutative S.sheaf ℱ
  GradedAlgebraSheaf.totalUnderlyingModuleIso S.sheaf
    (SheafOfModules.RingedSite.SymmetricPower.graded S.sheaf ℱ)

/-- Quasicoherence of the total symmetric-power algebra follows from that of its summands. -/
theorem degreeSumAlgebra_isQuasicoherent :
    ((restrictionAlong (degreeSumAlgebra ℱ).hom).obj
      (unitModule (Opens.grothendieckTopology S) (degreeSumAlgebra ℱ).right)).IsQuasicoherent := by
  apply (quasiCoherentModuleProperty S).prop_of_iso (degreeSumUnderlyingIso ℱ)
  exact Modules.isQuasicoherent_coproduct (degreePiece ℱ)
    (fun n ↦ SheafOfModules.RingedSite.SymmetricPower.isQuasicoherent ℱ n)

/-- The existing total algebra, bundled as a quasicoherent algebra. -/
noncomputable def degreeSumQcAlgebra : S.QcAlgebraUnder :=
  ⟨degreeSumAlgebra ℱ, degreeSumAlgebra_isQuasicoherent ℱ⟩

/-- Send a generator to its degree-one symmetric tensor in the sheaf coproduct. -/
noncomputable def degreeSumGenerator :
    ℱ ⟶ QcAlgebraUnder.underlyingModule S (degreeSumQcAlgebra ℱ) :=
  (SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf ℱ).hom ≫
    Sigma.ι (degreePiece ℱ) 1 ≫ (degreeSumUnderlyingIso ℱ).hom

/-- The ordinary symmetric-algebra lift into the canonical total symmetric-power algebra. -/
noncomputable def degreeSumLiftApp (U : (Opens S)ᵒᵖ) :
    PresheafOfModules.SymmetricAlgebra.commRingObj S.presheaf ℱ.val U ⟶
      (degreeSumAlgebra ℱ).right.obj.obj U :=
  letI : Algebra (S.presheaf.obj U) ((degreeSumAlgebra ℱ).right.obj.obj U) :=
    ((degreeSumAlgebra ℱ).hom.hom.app U).hom.toAlgebra
  ConcreteCategory.ofHom (C := CommRingCat)
    (X := PresheafOfModules.SymmetricAlgebra.commRingObj S.presheaf ℱ.val U)
    (Y := (degreeSumAlgebra ℱ).right.obj.obj U)
    (_root_.SymmetricAlgebra.lift
    (A := (degreeSumAlgebra ℱ).right.obj.obj U)
    (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf
      (degreeSumGenerator ℱ).val U).hom).toRingHom

/-- On generators the sectionwise lift is the specified degree-one inclusion. -/
theorem degreeSumLiftApp_ι (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U) :
    (degreeSumLiftApp ℱ U).hom
      (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) =
      ((degreeSumGenerator ℱ).val.app U).hom x := by
  letI : Algebra (S.presheaf.obj U) ((degreeSumAlgebra ℱ).right.obj.obj U) :=
    ((degreeSumAlgebra ℱ).hom.hom.app U).hom.toAlgebra
  exact _root_.SymmetricAlgebra.lift_ι_apply _ x

private theorem liftApp_algebraMap_core (B : S.QcAlgebraUnder)
    (g : ℱ ⟶ QcAlgebraUnder.underlyingModule S B)
    (U : (Opens S)ᵒᵖ) (r : S.presheaf.obj U) :
    letI : Algebra (S.presheaf.obj U) (B.obj.right.obj.obj U) :=
      (B.obj.hom.hom.app U).hom.toAlgebra
    (_root_.SymmetricAlgebra.lift (A := B.obj.right.obj.obj U)
      (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf g.val U).hom).toRingHom
        (algebraMap (S.presheaf.obj U)
          (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) =
      (B.obj.hom.hom.app U).hom r := by
  letI : Algebra (S.presheaf.obj U) (B.obj.right.obj.obj U) :=
    (B.obj.hom.hom.app U).hom.toAlgebra
  let f : _root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U) →ₐ[S.presheaf.obj U]
      B.obj.right.obj.obj U :=
    _root_.SymmetricAlgebra.lift
      (R := S.presheaf.obj U) (M := ℱ.val.obj U) (A := B.obj.right.obj.obj U)
      (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf g.val U).hom
  exact f.commutes r

/-- The sectionwise lift agrees with the total algebra's structure map on scalars. -/
theorem degreeSumLiftApp_algebraMap (U : (Opens S)ᵒᵖ) (r : S.presheaf.obj U) :
    (degreeSumLiftApp ℱ U).hom
      (algebraMap (S.presheaf.obj U)
        (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) =
      ((degreeSumAlgebra ℱ).hom.hom.app U).hom r := by
  exact liftApp_algebraMap_core ℱ (degreeSumQcAlgebra ℱ) (degreeSumGenerator ℱ) U r

/-- The generator lift commutes with restriction. -/
theorem degreeSumLiftApp_naturality {U V : (Opens S)ᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val).map f ≫
      degreeSumLiftApp ℱ V =
    degreeSumLiftApp ℱ U ≫ (degreeSumAlgebra ℱ).right.obj.map f := by
  ext x
  change (degreeSumLiftApp ℱ V).hom
      (PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f x) =
    ((degreeSumAlgebra ℱ).right.obj.map f).hom ((degreeSumLiftApp ℱ U).hom x)
  induction x using _root_.SymmetricAlgebra.induction with
  | algebraMap r =>
    have h := congrArg (fun k ↦ k.hom r)
      (PresheafOfModules.SymmetricAlgebra.commRingUnit_naturality S.presheaf ℱ.val f)
    change algebraMap (S.presheaf.obj V)
      (_root_.SymmetricAlgebra (S.presheaf.obj V) (ℱ.val.obj V))
        ((S.presheaf.map f).hom r) =
      PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f
        (algebraMap (S.presheaf.obj U)
          (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) at h
    rw [← h, degreeSumLiftApp_algebraMap, degreeSumLiftApp_algebraMap]
    exact congrArg (fun k ↦ k.hom r) ((degreeSumAlgebra ℱ).hom.hom.naturality f)
  | ι x =>
    have h :
        PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val f
          (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) =
        _root_.SymmetricAlgebra.ι (S.presheaf.obj V) (ℱ.val.obj V)
          ((ℱ.val.map f).hom x) := by
      exact ModuleCat.symmetricAlgebra.mapRestrictScalars_ι
        (S.presheaf.map f).hom (ℱ.val.map f) x
    rw [h, degreeSumLiftApp_ι, degreeSumLiftApp_ι]
    exact congrArg (fun k ↦ k.hom x) ((degreeSumGenerator ℱ).val.naturality f)
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The sectionwise lift, before ring sheafification. -/
noncomputable def degreeSumLiftPresheaf :
    PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val ⟶
      (degreeSumAlgebra ℱ).right.obj where
  app := degreeSumLiftApp ℱ
  naturality _ _ f := degreeSumLiftApp_naturality ℱ f

/-- Descend the generator lift using the ring-sheafification universal map. -/
noncomputable def degreeSumLiftSheaf : sheaf ℱ ⟶ (degreeSumAlgebra ℱ).right :=
  ⟨sheafifyLift (Opens.grothendieckTopology S) (degreeSumLiftPresheaf ℱ)
    (degreeSumAlgebra ℱ).right.property⟩

/-- The descended lift preserves the structure map. -/
theorem degreeSumLiftSheaf_over :
    structureMap ℱ ≫ degreeSumLiftSheaf ℱ = (degreeSumAlgebra ℱ).hom := by
  apply Sheaf.hom_ext
  change (PresheafOfModules.SymmetricAlgebra.commRingUnit S.presheaf ℱ.val ≫
    toSheafify (Opens.grothendieckTopology S) _) ≫
      sheafifyLift (Opens.grothendieckTopology S) (degreeSumLiftPresheaf ℱ)
        (degreeSumAlgebra ℱ).right.property = _
  rw [Category.assoc, toSheafify_sheafifyLift]
  ext U r
  exact degreeSumLiftApp_algebraMap ℱ U r

/-- The canonical symmetric-algebra lift into the total symmetric powers. -/
noncomputable def degreeSumLift : qcAlgebra ℱ ⟶ degreeSumQcAlgebra ℱ :=
  ObjectProperty.homMk
    (Under.homMk (degreeSumLiftSheaf ℱ) (degreeSumLiftSheaf_over ℱ))

/-- The actual coproduct-valued inverse, with its map supplied by the generator lift. -/
noncomputable def underlyingToSum :
    QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) ⟶ ∐ degreePiece ℱ :=
  QcAlgebraUnder.underlyingModuleMap S (degreeSumLift ℱ) ≫
    (degreeSumUnderlyingIso ℱ).inv

/-- The generator lift and the homogeneous inclusion are inverse maps. -/
theorem underlyingToSum_inverse :
    sumToUnderlying ℱ ≫ underlyingToSum ℱ = 𝟙 _ ∧
      underlyingToSum ℱ ≫ sumToUnderlying ℱ = 𝟙 _ := by
  sorry

/-- Invertibility is certified by the displayed generator lift, rather than used to select it. -/
theorem sumToUnderlying_isIso : IsIso (sumToUnderlying ℱ) := by
  exact ⟨⟨underlyingToSum ℱ, (underlyingToSum_inverse ℱ).1,
    (underlyingToSum_inverse ℱ).2⟩⟩

/-- Comparison with categorical inversion is only a theorem about the displayed map. -/
theorem underlyingToSum_eq_inv :
    underlyingToSum ℱ = @inv _ _ _ _ (sumToUnderlying ℱ) (sumToUnderlying_isIso ℱ) := by
  letI := sumToUnderlying_isIso ℱ
  apply (cancel_epi (sumToUnderlying ℱ)).1
  rw [(underlyingToSum_inverse ℱ).1, IsIso.hom_inv_id]

/-- Projection from the sheaf coproduct, identity on one summand and zero on the others. -/
noncomputable def sumProjection (n : ℕ) : (∐ degreePiece ℱ) ⟶ degreePiece ℱ n :=
  Sigma.desc fun m ↦ if h : m = n then eqToHom (congrArg (degreePiece ℱ) h) else 0

/-- Homogeneous projection via the unique inverse of the specified comparison. -/
noncomputable def underlyingToDegreePiece (n : ℕ) :
    QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) ⟶ degreePiece ℱ n :=
  underlyingToSum ℱ ≫ sumProjection ℱ n

/-- The comparison restricts to the specified inclusion. -/
theorem sumToUnderlying_ι (n : ℕ) :
    Sigma.ι (degreePiece ℱ) n ≫ sumToUnderlying ℱ = degreePieceToUnderlying ℱ n := by
  exact Sigma.ι_desc _ _

/-- Projection splits the homogeneous inclusion. -/
@[simp]
theorem degreePiece_split (n : ℕ) :
    degreePieceToUnderlying ℱ n ≫ underlyingToDegreePiece ℱ n = 𝟙 _ := by
  letI := sumToUnderlying_isIso ℱ
  rw [← sumToUnderlying_ι ℱ n]
  simp [underlyingToDegreePiece, underlyingToSum_eq_inv, sumProjection, Sigma.ι_desc]

/-- Projection to a different degree kills a homogeneous inclusion. -/
theorem degreePiece_orthogonal {n m : ℕ} (h : n ≠ m) :
    degreePieceToUnderlying ℱ n ≫ underlyingToDegreePiece ℱ m = 0 := by
  letI := sumToUnderlying_isIso ℱ
  rw [← sumToUnderlying_ι ℱ n]
  simp [underlyingToDegreePiece, underlyingToSum_eq_inv, sumProjection, Sigma.ι_desc, h]

/-- Sections have finite homogeneous support locally on an open cover. -/
theorem locallyFiniteComponentSupport :
    LocallyFiniteComponentSupport S (QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ))
      (degreePiece ℱ) (degreePieceToUnderlying ℱ) (underlyingToDegreePiece ℱ) := sorry

/-- Homogeneous multiplication agrees with the existing total-algebra multiplication. -/
theorem degreePiece_mul (U : (Opens S)ᵒᵖ) (n m : ℕ)
    (a : (degreePiece ℱ n).val.obj U) (b : (degreePiece ℱ m).val.obj U) :
    (((degreePieceToUnderlying ℱ (n + m)).val.app U).hom
      (SheafOfModules.RingedSite.SymmetricPower.mulSectionLinear S.sheaf ℱ U n m a b) :
        (QcAlgebraUnder.sheaf S (qcAlgebra ℱ)).1.obj U) =
      (fun (x y : (QcAlgebraUnder.sheaf S (qcAlgebra ℱ)).1.obj U) ↦ x * y)
        (((degreePieceToUnderlying ℱ n).val.app U).hom a)
        (((degreePieceToUnderlying ℱ m).val.app U).hom b) := sorry

/-- The degree-zero identification sends the empty product to one. -/
theorem degreeZero_unit (U : (Opens S)ᵒᵖ) :
    (((SheafOfModules.RingedSite.SymmetricPower.degreeZeroIso S.sheaf ℱ).hom.val.app U).hom
      (SheafOfModules.RingedSite.SymmetricPower.oneSection S.sheaf ℱ U) :
        S.presheaf.obj U) = (1 : S.presheaf.obj U) := by
  let e := SheafOfModules.RingedSite.SymmetricPower.degreeZeroIso S.sheaf ℱ
  have h : SheafOfModules.RingedSite.SymmetricPower.one S.sheaf ℱ ≫ e.hom = 𝟙 _ := by
    calc
      _ = e.inv ≫ e.hom := congrArg (fun g ↦ g ≫ e.hom)
        (SheafOfModules.RingedSite.SymmetricPower.degreeZeroIso_inv S.sheaf ℱ).symm
      _ = _ := e.inv_hom_id
  exact congrArg (fun f : SheafOfModules.unit S.ringCatSheaf ⟶
      SheafOfModules.unit S.ringCatSheaf ↦ ((f.val.app U).hom) (1 : S.presheaf.obj U)) h

/-- The locally finite grading on the existing quasi-coherent symmetric algebra. -/
noncomputable def graded : GradedQcAlgebra S where
  algebra := qcAlgebra ℱ
  degreePiece := degreePiece ℱ
  one := SheafOfModules.RingedSite.SymmetricPower.oneSection S.sheaf ℱ
  mul := SheafOfModules.RingedSite.SymmetricPower.mulSectionLinear S.sheaf ℱ
  map_one := SheafOfModules.RingedSite.SymmetricPower.oneSection_map S.sheaf ℱ
  map_mul := SheafOfModules.RingedSite.SymmetricPower.mulSection_map S.sheaf ℱ
  mul_assoc := SheafOfModules.RingedSite.SymmetricPower.mulSection_assoc S.sheaf ℱ
  one_mul := SheafOfModules.RingedSite.SymmetricPower.oneSection_mul S.sheaf ℱ
  mul_one := SheafOfModules.RingedSite.SymmetricPower.mulSection_one S.sheaf ℱ
  degreePieceToUnderlying := degreePieceToUnderlying ℱ
  underlyingToDegreePiece := underlyingToDegreePiece ℱ
  degreePiece_split := degreePiece_split ℱ
  degreePiece_orthogonal := degreePiece_orthogonal ℱ
  underlying_eq_sum_components := locallyFiniteComponentSupport ℱ
  algebra_respects_grading := degreePiece_mul ℱ

/-- The symmetric algebra has its canonical unit-preserving degree-zero trivialization. -/
noncomputable def degreeZero : GradedQcAlgebra.DegreeZeroTrivialization S (graded ℱ) where
  iso := SheafOfModules.RingedSite.SymmetricPower.degreeZeroIso S.sheaf ℱ
  unit_compatible := degreeZero_unit ℱ

/-- The homogeneous pieces are definitionally the corresponding symmetric powers. -/
@[simp]
theorem graded_degreePiece (n : ℕ) :
    (graded ℱ).degreePiece n = RingedSpace.SymmetricPower.sheaf ℱ n := rfl

/-- The grading retains the existing symmetric-algebra object. -/
@[simp]
theorem graded_algebra : (graded ℱ).algebra = qcAlgebra ℱ := rfl

/-- The explicit first-symmetric-power identification from the existing owner. -/
noncomputable def degreeOneIso : ℱ ≅ (graded ℱ).degreePiece 1 :=
  SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf ℱ

set_option backward.isDefEq.respectTransparency false in
/-- Degree one sends a local section to its one-input pure symmetric tensor. -/
theorem degreeOneIso_hom_app (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U) :
    (degreeOneIso ℱ).hom.val.app U x =
      (moduleSheafificationUnitToVal S.sheaf
        (RingedSpace.SymmetricPower.presheaf ℱ 1)).app U
          (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U)
            (fun _ : SymmetricPower.UFin 1 => x)) := by
  have hη : moduleSheafificationUnitToVal S.sheaf ℱ.val =
      (moduleSheafificationValIso S.sheaf ℱ).inv.val := by
    let e := moduleSheafificationValIso S.sheaf ℱ
    have h : (moduleSheafificationHomEquiv S.sheaf ℱ.val ℱ) e.hom = 𝟙 ℱ.val := by
      change ((moduleSheafificationAdjunction S.sheaf).homEquiv _ _
        ((moduleSheafification S.sheaf).map (valRestrictionIso S.sheaf ℱ).hom ≫
          (moduleSheafificationCounit S.sheaf).app ℱ)) ≫
        (valRestrictionIso S.sheaf ℱ).inv = _
      rw [Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_symm_id]
      simp
    haveI : IsIso e.hom.val :=
      ((SheafOfModules.forget _).mapIso e).isIso_hom
    apply (cancel_mono e.hom.val).1
    change _ = (e.inv ≫ e.hom).val
    rw [e.inv_hom_id]
    exact h
  let d := (PresheafOfModules.SymmetricPower.degreeOneIso S.presheaf ℱ.val).hom
  have h := congrArg (fun f => f.app U x)
    ((moduleSheafificationUnit S.sheaf).naturality d)
  change (moduleSheafificationUnitToVal S.sheaf
      (RingedSpace.SymmetricPower.presheaf ℱ 1)).app U (d.app U x) =
    ((moduleSheafification S.sheaf).map d).val.app U
      ((moduleSheafificationUnitToVal S.sheaf ℱ.val).app U x) at h
  change ((moduleSheafification S.sheaf).map d).val.app U
    ((moduleSheafificationValIso S.sheaf ℱ).inv.val.app U x) = _
  rw [← hη]
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The first-degree identification followed by inclusion is the actual ring-sheafification
unit on a symmetric-algebra generator. -/
theorem degreeOneIso_hom_inclusion_app (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U) :
    ((degreePieceToUnderlying ℱ 1).val.app U).hom
        (((degreeOneIso ℱ).hom.val.app U).hom x) =
      (sectionUnitApp ℱ U).hom
        (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) := by
  rw [degreeOneIso_hom_app]
  simpa using degreePieceToUnderlying_unit_mk ℱ 1 U
    (fun _ : SymmetricPower.UFin 1 => x)

end AlgebraicGeometry.Scheme.SymmetricAlgebra
