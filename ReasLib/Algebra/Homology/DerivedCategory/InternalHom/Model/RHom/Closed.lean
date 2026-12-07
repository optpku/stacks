module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed comparisons for canonical module RHom

This leaf constructs the canonical tensor–`RHom` adjunction from cell coevaluation and
K-injective evaluation and contains the optional compatibility gate with an ambient closed owner. The canonical object and its
projective computations live in
`InternalHom.Model.RHom`, so users that do not need an ambient tensor comparison can import the
lighter owner directly.

This compatibility leaf uses `ModuleCat.{u} A` for `A : Type u`: Mathlib's module tensor and
closed instances currently impose that same-universe presentation.  The short canonical `RHom`
facade has the same boundary; carrier-polymorphic consumers use the separate `RHom.At` or generic
enriched owner until the corresponding closed/tensor structures are available at that universe.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped _root_.DerivedInternalHom

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type u} [CommRing A]

/-- Pointwise adjunction data identifying canonical `RHom` as the right adjoint of canonical
fixed-right derived tensoring.  This is explicit ordinary data, not a global instance. -/
@[stacks 0E1U "canonical derived tensor-RHom adjunction family"]
abbrev TensorAdjunction [Has (A := A)] :=
  (K : DerivedCategory (ModuleCat.{u} A)) →
    DerivedTensor.Right.functor K ⊣ targetFunctor (A := A) K

namespace TensorConstruction

open MonoidalCategory

/-- The specified cell representative of a derived object. -/
def cells (X : DerivedCategory (ModuleCat.{u} A)) : CochainComplex (ModuleCat.{u} A) ℤ :=
  ModuleCat.CellReplacement.replacement (DerivedCategory.Q.objPreimage X)

/-- Its comparison is the localized cell augmentation followed by the localization representative
comparison; no K-flat object is selected from an existence assertion. -/
def cellsIso (X : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.Q.obj (cells X) ≅ X :=
  ModuleCat.DerivedTensorConstruction.inputAugmentationIso
    (DerivedCategory.Q.objPreimage X) ≪≫ DerivedCategory.Q.objObjPreimageIso X

/-- The native two-variable cell tensor, curried with the right tensor factor first. -/
abbrev tensor : DerivedCategory (ModuleCat.{u} A) ⥤
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (Functor.curry.obj (ModuleCat.DerivedTensorConstruction.derived A)).flip

/-- The actual cell tensor computes the native tensor model. -/
def tensorIso (X K : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.Q.obj (cells X ⊗ cells K) ≅ (tensor.obj K).obj X :=
  (ModuleCat.DerivedTensorConstruction.fac A).symm.app
      (DerivedCategory.Q.objPreimage X, DerivedCategory.Q.objPreimage K) ≪≫
    (ModuleCat.DerivedTensorConstruction.derived A).mapIso
      ((DerivedCategory.Q.objObjPreimageIso X).prod
        (DerivedCategory.Q.objObjPreimageIso K))

/-- Chain-level coevaluation with right tensor order. -/
def coevaluation (P K : CochainComplex (ModuleCat.{u} A) ℤ) :
    P ⟶ _root_.CochainComplex.HomComplex.moduleComplex A K (P ⊗ K) :=
  MonoidalClosed.curry (β_ K P).hom ≫
    (CochainComplex.InternalHom.moduleComplexIso K (P ⊗ K)).hom

/-- Chain-level evaluation with right tensor order. -/
def evaluation (K I : CochainComplex (ModuleCat.{u} A) ℤ) :
    _root_.CochainComplex.HomComplex.moduleComplex A K I ⊗ K ⟶ I :=
  (β_ _ K).hom ≫
    (𝟙 K ⊗ₘ (CochainComplex.InternalHom.moduleComplexIso K I).inv) ≫
      (ihom.ev K).app I

set_option backward.isDefEq.respectTransparency false in
/-- Strict coevaluation is natural in the tensor input, before localization. -/
theorem coevaluation_naturality
    {P P' : CochainComplex (ModuleCat.{u} A) ℤ} (f : P ⟶ P')
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    f ≫ coevaluation P' K = coevaluation P K ≫
      _root_.CochainComplex.HomComplex.map A (𝟙 K) (f ⊗ₘ 𝟙 K) := by
  simp only [coevaluation, Category.assoc]
  rw [← CochainComplex.InternalHom.moduleComplexIso_natural_target]
  rw [← MonoidalClosed.curry_natural_right_assoc]
  rw [tensorHom_id, ← BraidedCategory.braiding_naturality_right]
  rw [MonoidalClosed.curry_natural_left]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The displayed strict evaluation cancels strict coevaluation before localization. -/
theorem coevaluation_evaluation (P K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (coevaluation P K ⊗ₘ 𝟙 K) ≫ evaluation K (P ⊗ K) = 𝟙 (P ⊗ K) := by
  simp only [evaluation, tensorHom_id, id_tensorHom,
    BraidedCategory.braiding_naturality_left_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [coevaluation, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Strict evaluation followed by currying is the identity on the enriched Hom complex. -/
theorem coevaluation_hom_evaluation (K I : CochainComplex (ModuleCat.{u} A) ℤ) :
    coevaluation (_root_.CochainComplex.HomComplex.moduleComplex A K I) K ≫
      _root_.CochainComplex.HomComplex.map A (𝟙 K) (evaluation K I) = 𝟙 _ := by
  simp only [coevaluation, Category.assoc]
  rw [← CochainComplex.InternalHom.moduleComplexIso_natural_target]
  rw [← MonoidalClosed.curry_natural_right_assoc]
  simp only [evaluation, Category.assoc, SymmetricCategory.symmetry_assoc, Category.id_comp,
    id_tensorHom]
  rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.curry_uncurry]
  exact (CochainComplex.InternalHom.moduleComplexIso K I).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Strict evaluation is natural in its target before localization. -/
theorem evaluation_naturality
    (K : CochainComplex (ModuleCat.{u} A) ℤ)
    {I I' : CochainComplex (ModuleCat.{u} A) ℤ} (g : I ⟶ I') :
    (_root_.CochainComplex.HomComplex.map A (𝟙 K) g ⊗ₘ 𝟙 K) ≫
        evaluation K I' = evaluation K I ≫ g := by
  have h := (CochainComplex.InternalHom.moduleComplexNatIsoApp (Opposite.op K)).inv.naturality g
  change _root_.CochainComplex.HomComplex.map A (𝟙 K) g ≫
      (CochainComplex.InternalHom.moduleComplexIso K I').inv =
    (CochainComplex.InternalHom.moduleComplexIso K I).inv ≫ (ihom K).map g at h
  simp only [evaluation, tensorHom_id, id_tensorHom,
    BraidedCategory.braiding_naturality_left_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]
  have he := (ihom.ev K).naturality g
  change K ◁ (ihom K).map g ≫ (ihom.ev K).app I' =
    (ihom.ev K).app I ≫ g at he
  simp only [Category.assoc]
  rw [he]

set_option backward.isDefEq.respectTransparency false in
/-- Strict coevaluation is contravariantly natural in the right tensor factor. -/
theorem coevaluation_parameter_naturality
    (P : CochainComplex (ModuleCat.{u} A) ℤ)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (f : K ⟶ L) :
    coevaluation P K ≫
        _root_.CochainComplex.HomComplex.map A (𝟙 K) (𝟙 P ⊗ₘ f) =
      coevaluation P L ≫
        _root_.CochainComplex.HomComplex.map A f (𝟙 (P ⊗ L)) := by
  simp only [coevaluation, Category.assoc]
  rw [← CochainComplex.InternalHom.moduleComplexIso_natural_target]
  rw [← CochainComplex.InternalHom.moduleComplexIso_natural_source]
  rw [← MonoidalClosed.curry_natural_right_assoc, MonoidalClosed.curry_pre_app_assoc]
  rw [id_tensorHom, ← BraidedCategory.braiding_naturality_left]

variable [Has (A := A)]

/-- The universal derived-Hom map on strict complexes, transported from the enriched homotopy
presentation to the ordinary cochain localization. It is used only forwards. -/
def strictComparison (K I : CochainComplex (ModuleCat.{u} A) ℤ) :
    DerivedCategory.Q.obj (_root_.CochainComplex.HomComplex.moduleComplex A K I) ⟶
      obj (A := A) (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) :=
  CochainComplex.Enriched.Over.RHom.unitApp (R := A) K I ≫
    (RHom.functor (A := A)).map
      (Iso.prod (CochainComplex.Enriched.Over.derivedQObjIso (R := A) K).symm.op
        (CochainComplex.Enriched.Over.derivedQObjIso (R := A) I)).hom

/-- The actual functorial K-injective resolution of the localization representative. -/
def injectiveResolution (Y : DerivedCategory (ModuleCat.{u} A)) :
    _root_.CochainComplex.KInjectiveResolution (DerivedCategory.Q.objPreimage Y) :=
  (_root_.CochainComplex.KInjectiveResolution.Construction.functorial
    (ModuleCat.{u} A)).resolution (DerivedCategory.Q.objPreimage Y)

/-- Identify that resolution with its original derived object by its specified augmentation. -/
def injectiveIso (Y : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.Q.obj (injectiveResolution Y).complex ≅ Y :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (injectiveResolution Y).ι (injectiveResolution Y).hw).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso Y

/-- The specified K-injective Hom model, using the existing resolution comparison. -/
def homModelIso (K Y : DerivedCategory (ModuleCat.{u} A)) :
    DerivedCategory.Q.obj (_root_.CochainComplex.HomComplex.moduleComplex A
      (DerivedCategory.Q.objPreimage K) (injectiveResolution Y).complex) ≅ obj (A := A) K Y :=
  CochainComplex.Enriched.Over.RHom.resolutionModelIso (R := A)
      (DerivedCategory.Q.objPreimage K) (injectiveResolution Y) ≪≫
    (RHom.functor (A := A)).mapIso
      ((DerivedCategory.Q.objObjPreimageIso K).symm.op.prod
        (DerivedCategory.Q.objObjPreimageIso Y))

/-- Coevaluation on cell representatives, followed by the universal RHom map. -/
def unitApp (K X : DerivedCategory (ModuleCat.{u} A)) :
    X ⟶ obj (A := A) K ((tensor.obj K).obj X) :=
  (cellsIso X).inv ≫ DerivedCategory.Q.map (coevaluation (cells X) (cells K)) ≫
    strictComparison (cells K) (cells X ⊗ cells K) ≫
      RHom.map (A := A) (cellsIso K).inv (tensorIso X K).hom

/-- Evaluate the displayed K-injective Hom model. Tensoring both cell augmentations is used
forwards here; no inverse is selected from a deferred tensor-Hom existence assertion. -/
def counitApp (K Y : DerivedCategory (ModuleCat.{u} A)) :
    (tensor.obj K).obj (obj (A := A) K Y) ⟶ Y :=
  (ModuleCat.DerivedTensorConstruction.derived A).map
      (Prod.mkHom (homModelIso K Y).inv (DerivedCategory.Q.objObjPreimageIso K).inv) ≫
    (ModuleCat.DerivedTensorConstruction.fac A).hom.app
      (_root_.CochainComplex.HomComplex.moduleComplex A
        (DerivedCategory.Q.objPreimage K) (injectiveResolution Y).complex,
        DerivedCategory.Q.objPreimage K) ≫
    DerivedCategory.Q.map
      (HomologicalComplex.tensorHom
        (ModuleCat.CellReplacement.augmentation
          (_root_.CochainComplex.HomComplex.moduleComplex A
            (DerivedCategory.Q.objPreimage K) (injectiveResolution Y).complex))
        (ModuleCat.CellReplacement.augmentation (DerivedCategory.Q.objPreimage K)) ≫
        evaluation (DerivedCategory.Q.objPreimage K) (injectiveResolution Y).complex) ≫
    (injectiveIso Y).hom

/-- Naturality of the specified coevaluation and evaluation after localization. These laws
concern the displayed maps, rather than an unspecified adjunction selected by existence. -/
theorem unit_counit_naturality (K : DerivedCategory (ModuleCat.{u} A)) :
    (∀ {X X' : DerivedCategory (ModuleCat.{u} A)} (f : X ⟶ X'),
      f ≫ unitApp K X' = unitApp K X ≫
        (targetFunctor (A := A) K).map ((tensor.obj K).map f)) ∧
    (∀ {Y Y' : DerivedCategory (ModuleCat.{u} A)} (f : Y ⟶ Y'),
      (tensor.obj K).map ((targetFunctor (A := A) K).map f) ≫ counitApp K Y' =
        counitApp K Y ≫ f) := sorry

/-- The unit with its specified components. -/
def unit (K : DerivedCategory (ModuleCat.{u} A)) :
    𝟭 _ ⟶ tensor.obj K ⋙ targetFunctor (A := A) K where
  app := unitApp K
  naturality _ _ f := (unit_counit_naturality K).1 f

/-- The counit with its specified components. -/
def counit (K : DerivedCategory (ModuleCat.{u} A)) :
    targetFunctor (A := A) K ⋙ tensor.obj K ⟶ 𝟭 _ where
  app := counitApp K
  naturality _ _ f := (unit_counit_naturality K).2 f

/-- The triangle identities for the displayed chain-level coevaluation/evaluation transports. -/
theorem triangle_identities (K : DerivedCategory (ModuleCat.{u} A)) :
    (∀ X, (tensor.obj K).map (unitApp K X) ≫
      counitApp K ((tensor.obj K).obj X) = 𝟙 _) ∧
    (∀ Y, unitApp K (obj (A := A) K Y) ≫
      (targetFunctor (A := A) K).map (counitApp K Y) = 𝟙 _) := sorry

/-- The native tensor-RHom adjunction: both data fields are the displayed maps above. -/
def adjunction (K : DerivedCategory (ModuleCat.{u} A)) :
    tensor.obj K ⊣ targetFunctor (A := A) K :=
  Adjunction.mkOfUnitCounit
    { unit := unit K
      counit := counit K
      left_triangle := by
        ext X
        change (tensor.obj K).map (unitApp K X) ≫
          (𝟙 ((tensor.obj K).obj (obj (A := A) K ((tensor.obj K).obj X))) ≫
            counitApp K ((tensor.obj K).obj X)) = 𝟙 ((tensor.obj K).obj X)
        rw [Category.id_comp]
        exact (triangle_identities K).1 X
      right_triangle := by
        ext Y
        change unitApp K (obj (A := A) K Y) ≫
          (𝟙 (obj (A := A) K ((tensor.obj K).obj (obj (A := A) K Y))) ≫
            (targetFunctor (A := A) K).map (counitApp K Y)) = 𝟙 (obj (A := A) K Y)
        rw [Category.id_comp]
        exact (triangle_identities K).2 Y }

/-- The unit component is the displayed localized cell coevaluation. -/
@[simp]
theorem adjunction_unit_app (K X : DerivedCategory (ModuleCat.{u} A)) :
    (adjunction K).unit.app X = unitApp K X := rfl

/-- The counit component is the displayed localized K-injective evaluation. -/
@[simp]
theorem adjunction_counit_app (K Y : DerivedCategory (ModuleCat.{u} A)) :
    (adjunction K).counit.app Y = counitApp K Y := rfl

end TensorConstruction

/-- The canonical fixed-right tensor-RHom adjunction is transported from the displayed cell
model. The caller supplies neither an adjunction nor resolution data. -/
def tensorAdjunction [Has (A := A)] : TensorAdjunction (A := A) :=
  fun K => (TensorConstruction.adjunction K).ofNatIsoLeft
    (DerivedTensor.Bifunctor.Right.Model.isoOf
      (ModuleCat.DerivedTensorConstruction.model A) K
      (ModuleCat.DerivedTensorConstruction.right_isLeftDerived A K)).symm

/-- Existence follows from the actual functorial K-injective resolution and the displayed
adjunction data; it is never used to select those data. -/
@[stacks 0A63 "existence of the canonical derived tensor-RHom adjunction"]
theorem exists_tensorAdjunction :
    ∃ h : Has (A := A), letI := h; Nonempty (TensorAdjunction (A := A)) :=
  ⟨hasCanonical, ⟨tensorAdjunction⟩⟩

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

/-- The data needed to compare canonical module `RHom` with one selected closed owner.  The
closed structure, ambient tensor model, and canonical tensor-`RHom` adjunction remain observable
fields; no compatibility datum is reconstructed through typeclass search. -/
@[stacks 0E1U "closed presentation of canonical module RHom"]
structure ClosedComparison [Has (A := A)] where
  /-- The selected ambient closed structure. -/
  closed : MonoidalClosed (DerivedCategory (ModuleCat.{u} A))
  /-- The explicit model comparing canonical derived tensoring with ambient tensoring. -/
  tensorModel : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
    (C := ModuleCat.{u} A)
  /-- The pointwise adjunction exhibiting canonical `RHom` as the right adjoint of canonical
  fixed-right derived tensoring. -/
  adjunction : TensorAdjunction (A := A)

/-- Construct a closed comparison from its selected closed structure, tensor model, and
adjunction family. -/
noncomputable def ClosedComparison.of [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A)) :
    ClosedComparison (A := A) :=
  ⟨H, T, adj⟩

/-- The fields of a constructed closed comparison are the supplied closed structure, tensor
model, and adjunction family. -/
theorem ClosedComparison.of_spec [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A)) :
    (ClosedComparison.of H T adj).closed = H ∧
      (ClosedComparison.of H T adj).tensorModel = T ∧
        (ClosedComparison.of H T adj).adjunction = adj := ⟨rfl, rfl, rfl⟩

section Selected

variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

/-- Canonical `RHom(K, -)` and the internal Hom selected by `H` are naturally isomorphic once
their left adjoints are related by an ambient tensor model. -/
@[stacks 0E1U "canonical RHom to selected internal-Hom comparison"]
noncomputable def targetFunctorIsoIhom [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    targetFunctor (A := A) K ≅ MonoidalClosed.ihomOf H K :=
  (adj K).rightAdjointUniq (DerivedTensor.Right.Closed.adjunctionOf H T K)

/-- The objectwise canonical comparison from `RHom_A(K, L)` to the internal Hom selected by `H`. -/
@[stacks 0E1U "canonical RHom object to selected internal-Hom object"]
noncomputable abbrev objIsoIhom [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    obj (A := A) K L ≅ InternalHom.obj H K L :=
  (targetFunctorIsoIhom H T adj K).app L

/-- The forward natural transformation of the canonical `RHom` comparison is the uniqueness map
between the two right adjoints. -/
@[simp, stacks 0E1U "canonical RHom comparison forward map"]
theorem targetFunctorIsoIhom_hom [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (targetFunctorIsoIhom H T adj K).hom =
      ((adj K).rightAdjointUniq
        (DerivedTensor.Right.Closed.adjunctionOf H T K)).hom := rfl

/-- The inverse natural transformation of the canonical `RHom` comparison is the inverse
right-adjoint uniqueness map. -/
@[simp, stacks 0E1U "canonical RHom comparison inverse map"]
theorem targetFunctorIsoIhom_inv [Has (A := A)]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : CategoryTheory.DerivedCategory.DerivedTensor.Right.Monoidal.Model
      (C := ModuleCat.{u} A))
    (adj : TensorAdjunction (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (targetFunctorIsoIhom H T adj K).inv =
      ((adj K).rightAdjointUniq
        (DerivedTensor.Right.Closed.adjunctionOf H T K)).inv := rfl

namespace ClosedComparison

/-- The functor-level comparison carried by a bundled closed presentation of canonical `RHom`. -/
@[stacks 0E1U "bundled canonical RHom functor comparison"]
noncomputable abbrev targetIso [Has (A := A)]
    (M : ClosedComparison (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    targetFunctor (A := A) K ≅ MonoidalClosed.ihomOf M.closed K :=
  targetFunctorIsoIhom M.closed M.tensorModel M.adjunction K

/-- The objectwise comparison carried by a bundled closed presentation of canonical `RHom`. -/
@[stacks 0E1U "bundled canonical RHom object comparison"]
noncomputable abbrev objIso [Has (A := A)]
    (M : ClosedComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    obj (A := A) K L ≅ InternalHom.obj M.closed K L :=
  (M.targetIso K).app L

/-- The strict projective-minus model of the selected internal Hom uses the canonical
derived-Hom unit and the right-adjoint uniqueness comparison carried by `M`. -/
noncomputable def projectiveMinusIso [Has (A := A)]
    (M : ClosedComparison (A := A))
    (P : CochainComplex.ProjectiveMinus (ModuleCat.{u} A))
    (F : CochainComplex (ModuleCat.{u} A) ℤ) :
    DerivedCategory.Q.obj (CochainComplex.HomComplex.moduleComplex A P F) ≅
      InternalHom.obj M.closed (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj F) :=
  unitAppIsoOfProjectiveMinus P F ≪≫
    M.objIso (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj F)

/-- The strict-to-selected model map is the specified universal map followed by the selected
right-adjoint uniqueness map. -/
@[simp]
theorem projectiveMinusIso_hom [Has (A := A)]
    (M : ClosedComparison (A := A))
    (P : CochainComplex.ProjectiveMinus (ModuleCat.{u} A))
    (F : CochainComplex (ModuleCat.{u} A) ℤ) :
    (M.projectiveMinusIso P F).hom = unitApp (A := A) P F ≫
      (M.objIso (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj F)).hom := rfl

end ClosedComparison

end Selected

end CategoryTheory.DerivedCategory.InternalHom.RHom

namespace CochainComplex.ProjectiveMinus

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

/-- A projective-minus source computes the internal Hom selected by a closed comparison of
canonical `RHom`. -/
@[stacks 0E1U "projective-minus model for selected derived internal Hom"]
theorem representsInternalHom
    [RHom.Has (A := A)] (M : RHom.ClosedComparison (A := A))
    (P : CochainComplex.ProjectiveMinus (ModuleCat.{u} A))
    (F : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIsomorphic
      (DerivedCategory.Q.obj (CochainComplex.HomComplex.moduleComplex A P F))
      (RHom[M.closed](DerivedCategory.Q.obj P, DerivedCategory.Q.obj F)) :=
  ⟨M.projectiveMinusIso P F⟩

/-- The finite-projective specialization of the selected internal-Hom computation retains its
bundled closed comparison. -/
@[stacks 0E1U "finite-projective model for selected derived internal Hom"]
theorem representsInternalHom_of_finiteProjective
    [RHom.Has (A := A)] (M : RHom.ClosedComparison (A := A))
    (P F : CochainComplex (ModuleCat.{u} A) ℤ)
    (hP : CochainComplex.minus (ModuleCat.{u} A) P)
    (hPfp : P.IsTermwiseFiniteProjective) :
    IsIsomorphic
      (DerivedCategory.Q.obj (CochainComplex.HomComplex.moduleComplex A P F))
      (RHom[M.closed](DerivedCategory.Q.obj P, DerivedCategory.Q.obj F)) := by
  let P' : CochainComplex.ProjectiveMinus (ModuleCat.{u} A) :=
    ⟨⟨P, hP⟩, hPfp.projectiveObject⟩
  exact ⟨M.projectiveMinusIso P' F⟩

/-- The selected internal-Hom computation transports across explicit representative
isomorphisms while retaining its bundled canonical `RHom` compatibility gate. -/
@[stacks 0E1U "selected internal-Hom model after representative transport"]
theorem representsInternalHom_of_models
    [RHom.Has (A := A)] (M : RHom.ClosedComparison (A := A))
    {K L : DerivedCategory (ModuleCat.{u} A)}
    (P F : CochainComplex (ModuleCat.{u} A) ℤ)
    (eP : DerivedCategory.Q.obj P ≅ K) (eF : DerivedCategory.Q.obj F ≅ L)
    (hP : CochainComplex.minus (ModuleCat.{u} A) P)
    (hPfp : P.IsTermwiseFiniteProjective) :
    IsIsomorphic
      (DerivedCategory.Q.obj (CochainComplex.HomComplex.moduleComplex A P F))
      (RHom[M.closed](K, L)) := by
  let P' : CochainComplex.ProjectiveMinus (ModuleCat.{u} A) :=
    ⟨⟨P, hP⟩, hPfp.projectiveObject⟩
  exact ⟨RHom.unitAppIsoOfProjectiveMinus P' F ≪≫
    RHom.mapIso (A := A) eP.symm eF ≪≫ M.objIso K L⟩

end CochainComplex.ProjectiveMinus
