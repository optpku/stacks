module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0
public import ReasLib.CategoryTheory.Pretriangulated.K0.Universal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Algebra.Module.MinimalAxioms

/-!
# The action of perfect-complex K-theory on coherent K-theory

On a Noetherian scheme, derived tensor product gives coherent `K₀'` its canonical module
structure over perfect-complex `K₀`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

section Action

variable (X : Scheme.{u}) [IsNoetherian X]

/-- The bounded coherent-derived tensor of a perfect complex with a bounded coherent object. -/
noncomputable def tensorObj
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace))
    (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
    DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf) :=
  ⟨⟨(DerivedCategory.DerivedTensor.Right.functor M.obj.obj).obj K.obj,
      (RingedSpace.ModuleDerived.IsPerfect.tensorBoundedCoherentCohomology
        K.property M.property M.obj.property).2⟩,
    (RingedSpace.ModuleDerived.IsPerfect.tensorBoundedCoherentCohomology
      K.property M.property M.obj.property).1⟩

/-- The underlying derived object of `K0'.tensorObj` is the derived tensor product. -/
theorem tensorObj_obj
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace))
    (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
    (tensorObj X K M).obj.obj =
      (DerivedCategory.DerivedTensor.Right.functor M.obj.obj).obj K.obj := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Tensoring by a fixed perfect object kills the bounded coherent-derived triangle relations. -/
theorem relations_le_ker_smulOfDerived
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    TriangulatedK0.relations
        (DerivedCategory.Bounded.CohomologyIn
          (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) ≤
      (FreeAbelianGroup.lift fun M : DerivedCategory.Bounded.CohomologyIn
          (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf) ↦
        (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M))).ker := by
  letI resolutions := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
  have comm (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
      Nonempty ((DerivedCategory.DerivedTensor.Right.functor M.obj.obj).obj K.obj ≅
        (DerivedCategory.DerivedTensor.Right.functor K.obj).obj M.obj.obj) := by
    obtain ⟨eM, _⟩ :=
      DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight M.obj.obj
    obtain ⟨eK, _⟩ :=
      DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight K.obj
    exact ⟨eM.app K.obj ≪≫ β_ K.obj M.obj.obj ≪≫ (eK.app M.obj.obj).symm⟩
  let P := SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf
  have hmem (M : DerivedCategory.Bounded.CohomologyIn P) :
      DerivedCategory.cohomologyIn P
          ((DerivedCategory.DerivedTensor.Right.functor K.obj).obj M.obj.obj) ∧
        (DerivedCategory.TStructure.t.bounded : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace))
          ((DerivedCategory.DerivedTensor.Right.functor K.obj).obj M.obj.obj) := by
    have h := RingedSpace.ModuleDerived.IsPerfect.tensorBoundedCoherentCohomology
      K.property M.property M.obj.property
    obtain ⟨e⟩ := comm M
    exact ⟨(DerivedCategory.cohomologyIn P).prop_of_iso e h.1,
      (DerivedCategory.TStructure.t.bounded :
        ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)).prop_of_iso e h.2⟩
  letI shiftRight : (DerivedCategory.DerivedTensor.Right.functor K.obj).CommShift ℤ :=
    DerivedCategory.DerivedTensor.Right.commShift K.obj
  letI triangulatedRight : (DerivedCategory.DerivedTensor.Right.functor K.obj).IsTriangulated := by
    dsimp only [DerivedCategory.DerivedTensor.Right.functor]
    infer_instance
  let G := DerivedCategory.Bounded.CohomologyIn.ambient P ⋙
    DerivedCategory.DerivedTensor.Right.functor K.obj
  letI shiftG : G.CommShift ℤ := by dsimp only [G]; infer_instance
  letI triangulatedG : G.IsTriangulated := by dsimp only [G]; infer_instance
  let B := (DerivedCategory.TStructure.t.bounded :
    ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)).lift G (fun M ↦ (hmem M).2)
  letI shiftB : B.CommShift ℤ :=
    ObjectProperty.instCommShiftFullSubcategoryLift _ G _
  letI triangulatedB : B.IsTriangulated := ObjectProperty.isTriangulated_lift _ G _
  let F := (DerivedCategory.Bounded.cohomologyIn P).lift B (fun M ↦ (hmem M).1)
  letI shiftF : F.CommShift ℤ :=
    ObjectProperty.instCommShiftFullSubcategoryLift _ B _
  letI triangulatedF : F.IsTriangulated := ObjectProperty.isTriangulated_lift _ B _
  have he (M : DerivedCategory.Bounded.CohomologyIn P) :
      TriangulatedK0.of (tensorObj X K M) = TriangulatedK0.of (F.obj M) := by
    obtain ⟨e⟩ := comm M
    apply TriangulatedK0.of_iso
    apply (DerivedCategory.Bounded.cohomologyIn P).isoMk
    apply (DerivedCategory.TStructure.t.bounded :
      ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)).isoMk
    exact e
  apply TriangulatedK0.relations_le_ker_of_distinguished
  intro T hT
  rw [he, he, he, ← map_add]
  exact congrArg (derivedK0Equiv X).symm
    (TriangulatedK0.of_distinguished (F.mapTriangle.obj T) (F.map_distinguished T hT))

/-- Tensoring by a fixed perfect object on bounded coherent-derived classes. -/
noncomputable def smulOfDerived
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    TriangulatedK0
        (DerivedCategory.Bounded.CohomologyIn
          (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) →+ K0' X :=
  TriangulatedK0.lift
    (fun M ↦ (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M)))
    (relations_le_ker_smulOfDerived X K)

/-- `smulOfDerived` sends a derived generator to its tensor-product class. -/
theorem smulOfDerived_of
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace))
    (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
    smulOfDerived X K (TriangulatedK0.of M) =
      (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M)) := by
  change TriangulatedK0.lift
      (fun M ↦ (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M)))
      (relations_le_ker_smulOfDerived X K) (TriangulatedK0.of M) = _
  exact TriangulatedK0.lift_of _ _ M

/-- Tensoring by a fixed perfect object as an additive endomorphism of `K0' X`. -/
noncomputable def smulOf
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) : K0' X →+ K0' X :=
  (smulOfDerived X K).comp (derivedK0Equiv X).toAddMonoidHom

/-- `smulOf` agrees with derived tensoring through the inverse derived comparison. -/
theorem smulOf_derivedK0Equiv_symm_of
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace))
    (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
    smulOf X K ((derivedK0Equiv X).symm (TriangulatedK0.of M)) =
      (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M)) := by
  change smulOfDerived X K
      ((derivedK0Equiv X) ((derivedK0Equiv X).symm (TriangulatedK0.of M))) = _
  rw [AddEquiv.apply_symm_apply]
  exact smulOfDerived_of X K M

/-- Perfect-object classes defining `smulOf` kill the triangulated relations. -/
theorem relations_le_ker_smul :
    TriangulatedK0.relations
        (RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) ≤
      (FreeAbelianGroup.lift fun K :
          RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace) ↦ smulOf X K).ker := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨⟨T, hT⟩, rfl⟩
  change FreeAbelianGroup.lift _ (TriangulatedK0.relation _ T) = 0
  simp only [TriangulatedK0.relation, map_sub, FreeAbelianGroup.lift_apply_of]
  rw [sub_sub, sub_eq_zero]
  have h : smulOfDerived X T.obj₂ =
      smulOfDerived X T.obj₁ + smulOfDerived X T.obj₃ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro M
    change smulOfDerived X T.obj₂ (TriangulatedK0.of M) =
      smulOfDerived X T.obj₁ (TriangulatedK0.of M) +
        smulOfDerived X T.obj₃ (TriangulatedK0.of M)
    simp only [smulOfDerived_of]
    let F₀ := (RingedSpace.ModuleDerived.perfect (X := X.toRingedSpace)).ι ⋙
      DerivedCategory.DerivedTensor.Right.functor M.obj.obj
    let F₁ := (DerivedCategory.TStructure.t.bounded).lift F₀
      (fun K ↦ (RingedSpace.ModuleDerived.IsPerfect.tensorBoundedCoherentCohomology
        K.property M.property M.obj.property).2)
    let F := (DerivedCategory.Bounded.cohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)).lift F₁
      (fun K ↦ (RingedSpace.ModuleDerived.IsPerfect.tensorBoundedCoherentCohomology
        K.property M.property M.obj.property).1)
    have hFT := F.map_distinguished T hT
    have hrel := TriangulatedK0.of_distinguished _ hFT
    simpa only [map_add, Functor.mapTriangle, Pretriangulated.Triangle.mk, F, F₁, F₀,
      ObjectProperty.lift, Functor.comp_obj, ObjectProperty.ι_obj, tensorObj] using
      congrArg (derivedK0Equiv X).symm hrel
  apply AddMonoidHom.ext
  intro m
  exact DFunLike.congr_fun h (derivedK0Equiv X m)

/-- The biadditive action of perfect-complex `K₀` on coherent `K₀'`. -/
noncomputable def smul : K0 X →+ K0' X →+ K0' X :=
  TriangulatedK0.lift (smulOf X) (relations_le_ker_smul X)

/-- The action of a perfect generator on an inverse derived generator is derived tensor product. -/
theorem smul_derivedK0Equiv_symm_of
    (K : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace))
    (M : DerivedCategory.Bounded.CohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)) :
    smul X (TriangulatedK0.of K)
        ((derivedK0Equiv X).symm (TriangulatedK0.of M)) =
      (derivedK0Equiv X).symm (TriangulatedK0.of (tensorObj X K M)) := by
  simpa only [smul, TriangulatedK0.lift_of] using
    (smulOf_derivedK0Equiv_symm_of X K M)

/-- Scalar multiplication of `K0 X` on `K0' X` is induced by derived tensor product. -/
noncomputable instance instSMul : SMul (K0 X) (K0' X) :=
  ⟨fun a m ↦ smul X a m⟩

/-- The tensor action distributes over addition in `K0' X`. -/
theorem smul_add_axiom (a : K0 X) (m n : K0' X) :
    a • (m + n) = a • m + a • n := by
  change smul X a (m + n) = smul X a m + smul X a n
  exact (smul X a).map_add m n

/-- Addition in `K0 X` distributes through the tensor action. -/
theorem add_smul_axiom (a b : K0 X) (m : K0' X) :
    (a + b) • m = a • m + b • m := by
  change smul X (a + b) m = smul X a m + smul X b m
  exact (smul X).map_add a b |> congrArg (fun f ↦ f m)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Multiplication in `K0 X` is compatible with the tensor action. -/
theorem mul_smul_axiom (a b : K0 X) (m : K0' X) :
    (a * b) • m = a • b • m := by
  letI tensorD : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
    RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace
  letI resolutions := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
  have h : (K0.mul X).compr₂ (smul X) =
      ((AddMonoidHom.compHom.comp (smul X)).compl₂ (smul X)) := by
    apply TriangulatedK0.hom_ext
    intro K
    apply TriangulatedK0.hom_ext
    intro L
    have h' :
        ((K0.mul X).compr₂ (smul X) (TriangulatedK0.of K) (TriangulatedK0.of L)).comp
            (derivedK0Equiv X).symm.toAddMonoidHom =
          (((AddMonoidHom.compHom.comp (smul X)).compl₂ (smul X))
            (TriangulatedK0.of K) (TriangulatedK0.of L)).comp
              (derivedK0Equiv X).symm.toAddMonoidHom := by
      apply TriangulatedK0.hom_ext
      intro M
      change smul X (K0.mul X (TriangulatedK0.of K) (TriangulatedK0.of L))
          ((derivedK0Equiv X).symm (TriangulatedK0.of M)) =
        smul X (TriangulatedK0.of K)
          (smul X (TriangulatedK0.of L)
            ((derivedK0Equiv X).symm (TriangulatedK0.of M)))
      rw [K0.mul_of, smul_derivedK0Equiv_symm_of, smul_derivedK0Equiv_symm_of,
        smul_derivedK0Equiv_symm_of]
      obtain ⟨eL, _⟩ :=
        DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight L.obj
      obtain ⟨eM, _⟩ :=
        DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight M.obj.obj
      obtain ⟨eLM, _⟩ :=
        DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight
          (tensorObj X L M).obj.obj
      apply congrArg (derivedK0Equiv X).symm
      apply TriangulatedK0.of_iso
      apply (DerivedCategory.Bounded.cohomologyIn
        (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)).isoMk
      apply (DerivedCategory.TStructure.t.bounded :
        ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)).isoMk
      exact eM.app _ ≪≫ whiskerRightIso (C := RingedSpace.ModuleDerived X.toRingedSpace) (eL.app K.obj) M.obj.obj ≪≫
        MonoidalCategoryStruct.associator
          (C := RingedSpace.ModuleDerived X.toRingedSpace) K.obj L.obj M.obj.obj ≪≫ whiskerLeftIso (C := RingedSpace.ModuleDerived X.toRingedSpace) K.obj (eM.app L.obj).symm ≪≫
          (eLM.app K.obj).symm
    apply AddMonoidHom.ext
    intro m
    obtain ⟨z, rfl⟩ := (derivedK0Equiv X).symm.surjective m
    exact DFunLike.congr_fun h' z
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b) m

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The structure-sheaf class acts identically on `K0' X`. -/
theorem one_smul_axiom (m : K0' X) : (1 : K0 X) • m = m := by
  letI tensorD : MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
    RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace
  letI resolutions := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
  have h : (smul X 1).comp (derivedK0Equiv X).symm.toAddMonoidHom =
      (derivedK0Equiv X).symm.toAddMonoidHom := by
    apply TriangulatedK0.hom_ext
    intro M
    change smul X 1 ((derivedK0Equiv X).symm (TriangulatedK0.of M)) =
      (derivedK0Equiv X).symm (TriangulatedK0.of M)
    rw [K0.one_eq, smul_derivedK0Equiv_symm_of]
    obtain ⟨eM, _⟩ :=
      DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight M.obj.obj
    apply congrArg (derivedK0Equiv X).symm
    apply TriangulatedK0.of_iso
    apply (DerivedCategory.Bounded.cohomologyIn
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf)).isoMk
    apply (DerivedCategory.TStructure.t.bounded :
      ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)).isoMk
    let eunit : (K0.unitObject X).obj ≅ 𝟙_ (RingedSpace.ModuleDerived X.toRingedSpace) :=
      DerivedCategory.Q.mapIso
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).mapIso
          (RingedSpace.unitIsoTensorUnit X.toRingedSpace))
    exact eM.app _ ≪≫ whiskerRightIso (C := RingedSpace.ModuleDerived X.toRingedSpace) eunit M.obj.obj ≪≫ MonoidalCategoryStruct.leftUnitor (C := RingedSpace.ModuleDerived X.toRingedSpace) M.obj.obj
  obtain ⟨z, rfl⟩ := (derivedK0Equiv X).symm.surjective m
  exact DFunLike.congr_fun h z

/-- The canonical `K0 X`-module structure on coherent `K0' X`. -/
noncomputable instance instModule : Module (K0 X) (K0' X) :=
  Module.ofMinimalAxioms (smul_add_axiom X) (add_smul_axiom X)
    (mul_smul_axiom X) (one_smul_axiom X)

end Action

end AlgebraicGeometry.Scheme.K0'
