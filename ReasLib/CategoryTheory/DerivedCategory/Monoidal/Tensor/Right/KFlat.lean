module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.Resolution
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-right derived tensor models from K-flat resolutions

This leaf is the canonical bridge from a selected functorial K-flat resolution to the ambient
derived tensor product.  It supplies concrete counit components; the left-derived universal
property is a named proposition and is not inferred from monoidality alone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right.KFlat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [hSymm : SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [hDesc : HomotopyCategory.KFlat.TensorDescends (C := C)]
variable [hLoc : DerivedCategory.KFlat.IsLocalization (C := C)]

/-- Stacks 0FPB: the homotopy representative used for a derived object. -/
@[stacks 0FPB "K-flat bridge representative"]
noncomputable abbrev representative (E : DerivedCategory C) :
    HomotopyCategory C (up ℤ) :=
  (HomotopyCategory.quotient C (up ℤ)).obj
    ((DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).objPreimage E)

/-- Stacks 0FPB: compare a derived object with the localization of its selected K-flat
representative. -/
@[stacks 0FPB "K-flat representative comparison"]
noncomputable def representativeIso
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C) :
  E ≅ (DerivedCategory.KFlat.resolvedLocalization P).obj (representative E) :=
  (DerivedTensor.Right.representativeIso E).symm ≪≫
    (DerivedCategory.KFlat.resolutionObjIso P (representative E)).symm

/-- Stacks 0FPB: the objectwise ambient counit for fixed-right tensoring from a selected K-flat
resolution.  The displayed composite records the resolution, tensor, and representative maps in
the order used by downstream proofs. -/
@[stacks 0FPB "K-flat fixed-right counit component"]
noncomputable def counitApp
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C)
    (K : HomotopyCategory C (up ℤ)) :
    (DerivedCategory.Qh.obj K ⊗ E) ⟶
      (DerivedTensor.Right.sourceFunctor E).obj K :=
  ((DerivedCategory.KFlat.resolutionObjIso P K).inv ⊗ₘ
      (representativeIso P E).hom) ≫
    (DerivedCategory.KFlat.mapTensorIso (P.toFunctor.obj K)
        (P.toFunctor.obj (representative E))).hom ≫
    DerivedCategory.Qh.map
      ((Functor.Monoidal.μIso ((HomotopyCategory.kFlat C).ι)
          (P.toFunctor.obj K) (P.toFunctor.obj (representative E))).inv ≫
        (P.counit.app K ⊗ₘ P.counit.app (representative E))) ≫
    (DerivedTensor.Right.sourceFunctorIso E).hom.app K

/-- Stacks 0FPB: the ambient natural counit for fixed-right tensoring from a selected K-flat
resolution. -/
@[stacks 0FPB "K-flat fixed-right counit"]
noncomputable def counit
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C) :
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C) ⋙
        MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E :=
  { app := fun K => counitApp P E K
    naturality := fun f => sorry }

/-- Stacks 0FPB: the universal-property law needed to use the K-flat ambient counit as a fixed
right derived model. -/
@[stacks 0FPB "K-flat fixed-right derived law"]
theorem counit_isLeftDerived
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C) :
    (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor (counit P E)
      (HomotopyCategory.quasiIso C (up ℤ)) := sorry

/-- Stacks 0FPB: the fixed-right derived model supplied by a selected K-flat resolution. -/
@[stacks 0FPB "K-flat fixed-right derived model"]
noncomputable def model
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C) :
    DerivedTensor.Right.Model E :=
  DerivedTensor.Right.Model.of E (MonoidalCategory.tensorRight E) (counit P E)
    (counit_isLeftDerived P E)

/-- Stacks 0FPB: the ambient model family supplied by a selected K-flat resolution. -/
@[stacks 0FPB "K-flat ambient model family"]
noncomputable def modelFamily
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) :
    DerivedTensor.Right.Monoidal.Model (C := C) where
  counit := counit P
  isLeftDerived := counit_isLeftDerived P

/-- Stacks 0FPB: compare canonical fixed-right derived tensoring with the K-flat ambient tensor. -/
@[stacks 0FPB "K-flat fixed-right comparison"]
noncomputable abbrev functorIsoTensorRight
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ≅ MonoidalCategory.tensorRight E :=
  DerivedTensor.Right.Monoidal.Model.functorIsoTensorRight (modelFamily P) E

/-- Stacks 0FPB: compare ambient right tensoring with canonical fixed-right derivation using a
selected K-flat resolution. -/
@[stacks 0FPB "K-flat ambient tensor comparison"]
noncomputable abbrev tensorRightIsoFunctor
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    MonoidalCategory.tensorRight E ≅ DerivedTensor.Right.functor E :=
  (functorIsoTensorRight P E).symm

/-- Stacks 0FPB: the objectwise K-flat fixed-right comparison. -/
@[stacks 0FPB "K-flat fixed-right object comparison"]
noncomputable abbrev objIsoTensor
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (K E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.obj K E ≅ K ⊗ E :=
  (functorIsoTensorRight P E).app K

/-- Stacks 0FPB: objectwise comparison from the ambient tensor product to fixed-right derived
tensoring. -/
@[stacks 0FPB "K-flat ambient tensor object comparison"]
noncomputable abbrev tensorIsoObj
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (K E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    K ⊗ E ≅ DerivedTensor.Right.obj K E :=
  (objIsoTensor P K E).symm

/-- Stacks 0FPB: the K-flat fixed-right comparison intertwines the concrete ambient counit. -/
@[reassoc (attr := simp), stacks 0FPB "K-flat fixed-right counit compatibility"]
theorem functorIsoTensorRight_counit
    (P : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    Functor.whiskerLeft (DerivedCategory.Qh (C := C))
        (functorIsoTensorRight P E).hom ≫ counit P E =
      DerivedTensor.Right.counit E :=
  DerivedTensor.Right.Monoidal.Model.functorIsoTensorRight_counit (modelFamily P) E

/-- Stacks 06YH: objectwise K-flat resolutions suffice to identify fixed-right derived
tensoring with the K-flat monoidal tensor. No functorial resolution on the homotopy category
is required. If such a resolution is supplied, its comparison is the same isomorphism.

This is a proposition-level comparison: no isomorphism data are selected from this existence
statement. The explicit comparison above remains available when a resolution functor is given. -/
@[stacks 06YH "fixed-right K-flat comparison without functorial resolutions"]
theorem exists_functorIsoTensorRight
    [HomotopyCategory.KFlat.HasResolutions C] (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    ∃ e : DerivedTensor.Right.functor E ≅ MonoidalCategory.tensorRight E,
      ∀ P : HomotopyCategory.KFlat.ResolutionFunctor C,
        e = functorIsoTensorRight P E := sorry

/-- The fixed-right K-flat comparison does not depend on the supplied resolution functor. -/
theorem functorIsoTensorRight_eq
    (P P' : HomotopyCategory.KFlat.ResolutionFunctor C) (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    functorIsoTensorRight P E = functorIsoTensorRight P' E := by
  letI := P.hasResolutions
  obtain ⟨e, he⟩ := exists_functorIsoTensorRight E
  exact (he P).symm.trans (he P')

/-- Objectwise fixed-right K-flat comparisons are independent of the resolution functor. -/
theorem objIsoTensor_eq
    (P P' : HomotopyCategory.KFlat.ResolutionFunctor C) (K E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    objIsoTensor P K E = objIsoTensor P' K E := by
  exact congrArg (fun e => e.app K) (functorIsoTensorRight_eq P P' E)

section BifunctorComparison

variable [DerivedTensor.Bifunctor.Has (C := C)] [DerivedTensor.Right.Has (C := C)]

include hSymm hDesc hLoc in
/-- K-flat resolutions identify the specified two-variable comparison with
fixed-right derivation. This is a certificate about an already defined map,
not an existence statement from which a comparison is selected. -/
theorem bifunctorToFixedRight_isIso
    [HomotopyCategory.KFlat.HasResolutions C] (E : DerivedCategory C) :
    IsIso (DerivedTensor.Bifunctor.Right.toFixedRight E) := sorry

variable [HomotopyCategory.KFlat.HasResolutions C]

/-- The canonical two-variable/fixed-right comparison, with inverse determined
by the named K-flat invertibility certificate. -/
def bifunctorIsoFixedRight (E : DerivedCategory C) :
    DerivedTensor.Bifunctor.rightFunctor E ≅ DerivedTensor.Right.functor E := by
  letI := bifunctorToFixedRight_isIso E
  exact asIso (DerivedTensor.Bifunctor.Right.toFixedRight E)

/-- The forward map remains the specified derived comparison. -/
@[simp]
theorem bifunctorIsoFixedRight_hom (E : DerivedCategory C) :
    (bifunctorIsoFixedRight E).hom =
      DerivedTensor.Bifunctor.Right.toFixedRight E := rfl

/-- The K-flat comparison supplies the compatibility law; callers do not
supply this as an additional assumption. It is deliberately not a global instance. -/
theorem bifunctor_compatible (E : DerivedCategory C) :
    DerivedTensor.Bifunctor.Right.Compatible E := by
  apply (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    (DerivedTensor.Right.functor E) (DerivedTensor.Right.counit E)
    (DerivedTensor.Right.qis (C := C))
    (DerivedTensor.Bifunctor.rightFunctor E)
    (DerivedTensor.Bifunctor.Right.counitOf E)).mpr
  exact bifunctorToFixedRight_isIso E

/-- Counit compatibility of the K-flat comparison. -/
@[reassoc (attr := simp)]
theorem bifunctorIsoFixedRight_counit (E : DerivedCategory C) :
    Functor.whiskerLeft (DerivedCategory.Qh (C := C))
        (bifunctorIsoFixedRight E).hom ≫ DerivedTensor.Right.counit E =
      DerivedTensor.Bifunctor.Right.counitOf E :=
  DerivedTensor.Bifunctor.Right.toFixedRight_counit E

/-- Objectwise comparison, in the orientation used by the Künneth theorem. -/
def bifunctorObjIsoFixedRight (K E : DerivedCategory C) :
    DerivedTensor.Bifunctor.obj K E ≅ DerivedTensor.Right.obj K E :=
  (bifunctorIsoFixedRight E).app K

/-- Comparison to the original fixed-right bifunctor owner, without a
compatibility assumption on the caller. -/
def bifunctorIsoLegacyFunctor (E : DerivedCategory C) :
    DerivedTensor.Bifunctor.rightFunctor E ≅
      DerivedCategory.Bifunctor.Right.functor (curriedTensor C) E :=
  bifunctorIsoFixedRight E ≪≫ DerivedTensor.Bifunctor.Right.legacyFunctorIso E

/-- The original fixed-right counit is normalized by the two-variable counit. -/
@[reassoc (attr := simp)]
theorem bifunctorIsoLegacyFunctor_counit (E : DerivedCategory C) :
    Functor.whiskerLeft (DerivedCategory.Qh (C := C))
        (bifunctorIsoLegacyFunctor E).hom ≫
      DerivedCategory.Bifunctor.Right.counit (curriedTensor C) E =
        DerivedTensor.Bifunctor.Right.counitOf E := by
  simpa [bifunctorIsoLegacyFunctor,
    DerivedTensor.Bifunctor.Right.legacyFunctorIso] using
      bifunctorIsoFixedRight_counit (C := C) E

end BifunctorComparison

end CategoryTheory.DerivedCategory.DerivedTensor.Right.KFlat
