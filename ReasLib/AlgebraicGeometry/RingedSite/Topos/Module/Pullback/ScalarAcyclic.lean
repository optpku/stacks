module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.RelativeKFlat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Relative.Unit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative acyclicity after extension of scalars

Scalar extension is compared with restriction of the right tensor factor using the
balanced-quotient comparison in `Tensor.Relative.ScalarExtension`. The two differentials
of its tensor bicomplex respect that comparison separately.
-/

@[expose] public section
open CategoryTheory
open ComplexShape
open SheafOfModules.RingedSite.Noncommutative
open SheafOfModules.RingedSite.Tensor.Relative

noncomputable section

universe u v w z

namespace SheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)

variable [(SheafOfModules.restrictScalars.{w} α).IsRightAdjoint]

/-- Extension of scalars, applied degreewise to cochain complexes.

This wrapper applies the existing scalar adjoint degreewise. Its underlying owner uses
the supplied `IsRightAdjoint` certificate; the explicit quotient model is compared to
that owner by `General.comparison`. -/
noncomputable abbrev extendScalarsComplex :
    CochainComplex (SheafOfModules.{w} R) ℤ ⥤
      CochainComplex (SheafOfModules.{w} S) ℤ :=
  (SheafOfModules.ChangeOfRings.extendScalars α).mapHomologicalComplex (ComplexShape.up ℤ)

@[simp]
theorem extendScalarsComplex_obj_X
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) (n : ℤ) :
    ((extendScalarsComplex α).obj K).X n =
      (SheafOfModules.ChangeOfRings.extendScalars α).obj (K.X n) := rfl

@[simp]
theorem extendScalarsComplex_map_f
    {K L : CochainComplex (SheafOfModules.{w} R) ℤ} (f : K ⟶ L) (n : ℤ) :
    ((extendScalarsComplex α).map f).f n =
      (SheafOfModules.ChangeOfRings.extendScalars α).map (f.f n) := rfl

@[simp]
theorem extendScalarsComplex_obj_d
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) (i j : ℤ) :
    ((extendScalarsComplex α).obj K).d i j =
      (SheafOfModules.ChangeOfRings.extendScalars α).map (K.d i j) := rfl

section RelativeTensor

variable [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Relative flatness survives every change of rings: the testing right-module
monomorphism is first restricted, and the tensor comparison identifies its image. -/
theorem extendScalars_isRelativelyFlat
    (M : SheafOfModules.{w} R) (hM : IsRelativelyFlat R M) :
    IsRelativelyFlat S ((extendScalars α).obj M) := by
  intro N N' f hf
  letI := hf
  letI : CategoryTheory.Limits.PreservesFiniteColimits
      (ScalarExtension.rightRestrictScalars.{u, v, w, w} α) :=
    SheafOfModules.restrictScalars_preservesFiniteColimits_of_sheafification
      (ScalarExtension.oppositeSheafMap α)
  letI : Mono ((ScalarExtension.rightRestrictScalars α).map f) := inferInstance
  let a : sheaf R ((ScalarExtension.rightRestrictScalars α).obj N) M ⟶
      sheaf R ((ScalarExtension.rightRestrictScalars α).obj N') M :=
    (bifunctor R).map
      (X := ((ScalarExtension.rightRestrictScalars α).obj N, M))
      (Y := ((ScalarExtension.rightRestrictScalars α).obj N', M))
      ((ScalarExtension.rightRestrictScalars α).map f, 𝟙 M)
  let b : sheaf S N ((extendScalars α).obj M) ⟶
      sheaf S N' ((extendScalars α).obj M) :=
    (bifunctor S).map (X := (N, (extendScalars α).obj M))
      (Y := (N', (extendScalars α).obj M)) (f, 𝟙 ((extendScalars α).obj M))
  let e := ScalarExtension.sheafUnitIso.{u, v, w, 0} α N M
  let e' := ScalarExtension.sheafUnitIso.{u, v, w, 0} α N' M
  letI : Mono a := hM ((ScalarExtension.rightRestrictScalars α).map f)
  have h := ScalarExtension.sheafUnitIso_naturality.{u, v, w, 0} α f (𝟙 M)
  rw [CategoryTheory.Functor.map_id] at h
  change a ≫ e'.hom = e.hom ≫ b at h
  have he : b = e.inv ≫ a ≫ e'.hom := by
    simpa only [← CategoryTheory.Category.assoc, e.inv_hom_id,
      CategoryTheory.Category.id_comp] using
      congrArg (fun k ↦ e.inv ≫ k) h.symm
  change Mono b
  rw [he]
  infer_instance

omit [(SheafOfModules.restrictScalars.{w} α).IsRightAdjoint] in
/-- Restriction on right-module test complexes preserves acyclicity. The finite-colimit
certificate here is the proved sheafification certificate, rather than its legacy instance. -/
theorem rightRestrictScalars_acyclic
    (N : CochainComplex (RightModule.{u, v, w, w} S) ℤ) (hN : N.Acyclic) :
    (((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).obj N).Acyclic := by
  letI : CategoryTheory.Limits.PreservesFiniteColimits
      (ScalarExtension.rightRestrictScalars.{u, v, w, w} α) :=
    SheafOfModules.restrictScalars_preservesFiniteColimits_of_sheafification
      (ScalarExtension.oppositeSheafMap α)
  exact fun n ↦ (hN n).map (ScalarExtension.rightRestrictScalars α)

/-- The balanced scalar-extension comparison commutes with both tensor differentials. -/
def scalarTensorBicomplexIso
    (N : CochainComplex (RightModule.{u, v, w, w} S) ℤ)
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) :
    (((CellReplacement.relativeTensorCurried (R := R)).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)).obj
        (((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).obj N)).obj K ≅
      (((CellReplacement.relativeTensorCurried (R := S)).mapBifunctorHomologicalComplex
        (up ℤ) (up ℤ)).obj N).obj ((extendScalarsComplex α).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ ScalarExtension.sheafUnitIso.{u, v, w, 0} α (N.X i) (K.X j)) ?_) ?_
  · rename_i i
    intro j j' hjj'
    have h := ScalarExtension.sheafUnitIso_naturality.{u, v, w, 0}
      α (𝟙 (N.X i)) (K.d j j')
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm
  · intro i i' hii'
    ext j : 1
    have h := ScalarExtension.sheafUnitIso_naturality.{u, v, w, 0}
      α (N.d i i') (𝟙 (K.X j))
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm

/-- The bicomplex comparison is the specified scalar-extension unit comparison
on every bidegree. -/
@[simp]
theorem scalarTensorBicomplexIso_hom_f_f
    (N : CochainComplex (RightModule.{u, v, w, w} S) ℤ)
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) (p q : ℤ) :
    ((scalarTensorBicomplexIso α N K).hom.f p).f q =
      (ScalarExtension.sheafUnitIso.{u, v, w, 0} α (N.X p) (K.X q)).hom := rfl

/-- The specified scalar tensor comparison on actual totalized complexes. -/
def scalarTensorComplexIso
    (N : CochainComplex (RightModule.{u, v, w, w} S) ℤ)
    (K : CochainComplex (SheafOfModules.{w} R) ℤ) :
    CellReplacement.tensorComplex
      (((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).obj N) K ≅
      CellReplacement.tensorComplex N ((extendScalarsComplex α).obj K) :=
  HomologicalComplex₂.total.mapIso (scalarTensorBicomplexIso α N K) (up ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The totalized scalar tensor comparison is natural in both chain maps. -/
theorem scalarTensorComplexIso_naturality
    {N N' : CochainComplex (RightModule.{u, v, w, w} S) ℤ}
    {K K' : CochainComplex (SheafOfModules.{w} R) ℤ} (f : N ⟶ N') (g : K ⟶ K') :
    HomologicalComplex.mapBifunctorMap
        (((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).map f) g
        (CellReplacement.relativeTensorCurried (R := R)) (up ℤ) ≫
        (scalarTensorComplexIso α N' K').hom =
      (scalarTensorComplexIso α N K).hom ≫
        HomologicalComplex.mapBifunctorMap f ((extendScalarsComplex α).map g)
          (CellReplacement.relativeTensorCurried (R := S)) (up ℤ) := by
  dsimp only [scalarTensorComplexIso, HomologicalComplex₂.total.mapIso_hom,
    HomologicalComplex.mapBifunctorMap]
  rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp]
  congr 1
  ext p q : 2
  simpa only [HomologicalComplex.comp_f,
    CategoryTheory.Functor.mapBifunctorHomologicalComplex_map_app_f_f,
    CategoryTheory.Functor.mapBifunctorHomologicalComplex_obj_map_f_f,
    CategoryTheory.Functor.mapHomologicalComplex_map_f,
    CategoryTheory.Functor.mapHomologicalComplex_obj_X,
    extendScalarsComplex_map_f, extendScalarsComplex_obj_X,
    scalarTensorBicomplexIso_hom_f_f, CellReplacement.relativeTensorCurried,
    Category.assoc] using
      ScalarExtension.sheafUnitIso_curried_naturality.{u, v, w, 0} α (f.f p) (g.f q)

/-- Arbitrary scalar extension preserves relative K-flatness. The acyclic input stays in
the first variable throughout; no interchange of the defining quantifiers is used. -/
theorem extendScalars_isKFlatFor
    (K : CochainComplex (SheafOfModules.{w} R) ℤ)
    (hK : K.IsKFlatFor (CellReplacement.relativeTensorCurried (R := R))) :
    ((extendScalarsComplex α).obj K).IsKFlatFor
      (CellReplacement.relativeTensorCurried (R := S)) := by
  intro N inst hN
  let N' := ((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).obj N
  let e := scalarTensorBicomplexIso α N K
  letI : HomologicalComplex.HasMapBifunctor N' K
      (CellReplacement.relativeTensorCurried (R := R)) (up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso e.symm (up ℤ)
  have ht := hK (rightRestrictScalars_acyclic α N hN)
  let E := HomologicalComplex₂.total.mapIso e (up ℤ)
  exact fun n ↦ (ht n).of_iso E

/-- An acyclic relatively K-flat complex stays acyclic after arbitrary scalar
extension.  Tensor with the right regular module of the target ring, restrict
that test to the source, and use the actual opposite-ring cell replacement. -/
theorem extendScalars_acyclic_of_isKFlatFor
    (K : CochainComplex (SheafOfModules.{w} R) ℤ)
    (hK : K.IsKFlatFor (CellReplacement.relativeTensorCurried (R := R)))
    (hKa : K.Acyclic) : ((extendScalarsComplex α).obj K).Acyclic := by
  let M : CochainComplex (RightModule.{u, v, w, w} S) ℤ :=
    (HomologicalComplex.single (RightModule.{u, v, w, w} S) (up ℤ) 0).obj
      (SheafOfModules.unit (oppositeSheaf S))
  let M' := ((ScalarExtension.rightRestrictScalars α).mapHomologicalComplex (up ℤ)).obj M
  have h0 := ScalarExtension.Opposite.acyclic_tensor_of_acyclic_isKFlatFor R K hK hKa M'
  let e := HomologicalComplex₂.total.mapIso (scalarTensorBicomplexIso α M K) (up ℤ)
  have h1 := fun n ↦ (h0 n).of_iso e
  have h2 := fun n ↦ (h1 n).of_iso
    (ScalarExtension.Unit.regularTensorComplexIso S ((extendScalarsComplex α).obj K))
  exact (ScalarExtension.Unit.acyclic_iff_underlying S ((extendScalarsComplex α).obj K)).mpr h2

end RelativeTensor

section MappingCone

variable [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Additive scalar extension commutes with the actual mapping cone. Both directions
are Mathlib's canonical maps on the degreewise binary biproducts. -/
def extendScalarsMappingConeIso
    {K L : CochainComplex (SheafOfModules.{w} R) ℤ} (f : K ⟶ L) :
    (extendScalarsComplex α).obj (CochainComplex.mappingCone f) ≅
      CochainComplex.mappingCone ((extendScalarsComplex α).map f) :=
  HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f (extendScalars α)

/-- Preservation of a particular quasi-isomorphism reduces to acyclicity of its
actual scalar-extended cone. This step has no K-flatness or tensor-symmetry hypothesis. -/
theorem extendScalars_map_quasiIso_iff_cone_acyclic
    {K L : CochainComplex (SheafOfModules.{w} R) ℤ} (f : K ⟶ L) :
    QuasiIso ((extendScalarsComplex α).map f) ↔
      ((extendScalarsComplex α).obj (CochainComplex.mappingCone f)).Acyclic := by
  rw [CochainComplex.IsKFlatFor.quasiIso_iff_acyclic_mappingCone]
  constructor
  · intro h n
    exact (h n).of_iso (extendScalarsMappingConeIso α f).symm
  · intro h n
    exact (h n).of_iso (extendScalarsMappingConeIso α f)

end MappingCone

/-- Relative goodness is preserved by arbitrary scalar extension.

Both assertions follow from the balanced tensor comparison. No flatness assumption on
the coefficient map is needed. -/
theorem extendScalars_relativeGood
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (K : CochainComplex (SheafOfModules.{w} R) ℤ)
    (hK : _root_.SheafOfModules.CellReplacement.relativeGood (R := R) K) :
    _root_.SheafOfModules.CellReplacement.relativeGood (R := S)
      ((extendScalarsComplex α).obj K) := by
  exact ⟨extendScalars_isKFlatFor α K hK.1,
    fun n ↦ extendScalars_isRelativelyFlat α (K.X n) (hK.2 n)⟩

/-- Extension of scalars preserves quasi-isomorphisms between relative-good complexes. -/
theorem extendScalars_map_relativeGood_quasiIso
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {K L : CochainComplex (SheafOfModules.{w} R) ℤ}
    (hK : _root_.SheafOfModules.CellReplacement.relativeGood (R := R) K)
    (hL : _root_.SheafOfModules.CellReplacement.relativeGood (R := R) L)
    (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((extendScalarsComplex α).map f) := by
  apply (extendScalars_map_quasiIso_iff_cone_acyclic α f).mpr
  exact extendScalars_acyclic_of_isKFlatFor α _
    (CochainComplex.IsKFlatFor.mappingCone_isKFlatFor
      (CellReplacement.relativeTensorCurried (R := R)) hK.1 hL.1 f)
    (CochainComplex.IsKFlatFor.acyclic_mappingCone_of_quasiIso f hf)

end SheafOfModules.ChangeOfRings
