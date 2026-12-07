module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat
public import ReasLib.CategoryTheory.Pretriangulated.K0.Additivity

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

/-- Derived tensoring two supported perfect objects preserves the support condition. -/
theorem tensorObj_isSupportedOn (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((DerivedCategory.DerivedTensor.Right.functor L.obj).obj K.obj) T := sorry

/-- The derived tensor product of two supported perfect objects. -/
noncomputable def tensorObj (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    RingedSpace.ModuleDerived.PerfectSupportedOn T :=
  let P := K0.tensorObj X
    (⟨K.obj, K.property.1⟩ :
      RingedSpace.ModuleDerived.Perfect)
    (⟨L.obj, L.property.1⟩ :
      RingedSpace.ModuleDerived.Perfect)
  ⟨P.obj, ⟨P.property, tensorObj_isSupportedOn X T K L⟩⟩

/-- The underlying derived object of `K0WithSupport.tensorObj` is the derived tensor product. -/
theorem tensorObj_obj (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    (tensorObj X T K L).obj =
      (DerivedCategory.DerivedTensor.Right.functor L.obj).obj K.obj := rfl

/-- Swapping supported perfect tensor factors does not change their Grothendieck class. -/
theorem tensorObj_class_comm (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    TriangulatedK0.of (tensorObj X T K L) =
      TriangulatedK0.of (tensorObj X T L K) := by
  letI := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
  obtain ⟨eL, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight L.obj
  obtain ⟨eK, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight K.obj
  exact TriangulatedK0.of_iso
    ((RingedSpace.ModuleDerived.perfectSupportedOn T).isoMk
      ((eL.app K.obj) ≪≫ β_ K.obj L.obj ≪≫ (eK.app L.obj).symm))

/-- Reassociating supported perfect tensor factors preserves their Grothendieck class. -/
theorem tensorObj_class_assoc (X : Scheme.{u}) (T : Set X)
    (K L M : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    TriangulatedK0.of (tensorObj X T (tensorObj X T K L) M) =
      TriangulatedK0.of (tensorObj X T K (tensorObj X T L M)) := by
  letI := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
  obtain ⟨eL, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight L.obj
  obtain ⟨eM, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight M.obj
  obtain ⟨eLM, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight
      (tensorObj X T L M).obj
  exact TriangulatedK0.of_iso
    ((RingedSpace.ModuleDerived.perfectSupportedOn T).isoMk
      ((eM.app (tensorObj X T K L).obj) ≪≫
        (MonoidalCategory.tensorRight M.obj).mapIso (eL.app K.obj) ≪≫
        α_ K.obj L.obj M.obj ≪≫
        (MonoidalCategory.tensorLeft K.obj).mapIso (eM.app L.obj).symm ≪≫
        (eLM.app K.obj).symm))

/-- Tensoring with a fixed supported perfect object kills the triangle relations in the other
variable. -/
theorem relations_le_ker_mulOf (X : Scheme.{u}) (T : Set X)
    (K : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    TriangulatedK0.relations
        (RingedSpace.ModuleDerived.PerfectSupportedOn T) ≤
      (FreeAbelianGroup.lift fun L :
          RingedSpace.ModuleDerived.PerfectSupportedOn T ↦
        TriangulatedK0.of (tensorObj X T K L)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨⟨Δ, hΔ⟩, rfl⟩
  let P := RingedSpace.ModuleDerived.perfectSupportedOn (X := X.toRingedSpace) T
  let F := P.lift (P.ι ⋙ DerivedCategory.DerivedTensor.Right.functor K.obj)
    (fun L ↦ (tensorObj X T L K).property)
  have hF := F.map_distinguished Δ hΔ
  have hrel : TriangulatedK0.relation P.FullSubcategory (F.mapTriangle.obj Δ) ∈
      TriangulatedK0.relations P.FullSubcategory :=
    AddSubgroup.subset_closure ⟨⟨F.mapTriangle.obj Δ, hF⟩, rfl⟩
  have hzero : TriangulatedK0.of (tensorObj X T Δ.obj₂ K) -
      TriangulatedK0.of (tensorObj X T Δ.obj₁ K) -
      TriangulatedK0.of (tensorObj X T Δ.obj₃ K) = 0 := by
    simpa [TriangulatedK0.relation, TriangulatedK0.of, F, ObjectProperty.lift,
      tensorObj, K0.tensorObj] using
      (QuotientAddGroup.eq_zero_iff _).mpr hrel
  change (FreeAbelianGroup.lift fun L :
      RingedSpace.ModuleDerived.PerfectSupportedOn T ↦
      TriangulatedK0.of (tensorObj X T K L)) (TriangulatedK0.relation _ Δ) = 0
  simpa only [TriangulatedK0.relation, map_sub, FreeAbelianGroup.lift_apply_of,
    tensorObj_class_comm X T K] using hzero

/-- Multiplication by the class of a fixed supported perfect complex. -/
noncomputable def mulOf (X : Scheme.{u}) (T : Set X)
    (K : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    K0WithSupport X T →+ K0WithSupport X T :=
  TriangulatedK0.lift (fun L ↦ TriangulatedK0.of (tensorObj X T K L))
    (relations_le_ker_mulOf X T K)

/-- `mulOf` sends a supported-perfect generator to its derived-tensor class. -/
theorem mulOf_of (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    mulOf X T K (TriangulatedK0.of L) =
      TriangulatedK0.of (tensorObj X T K L) := by
  simp [mulOf, TriangulatedK0.lift, TriangulatedK0.of]

/-- Supported-perfect classes defining `mulOf` kill the triangle relations. -/
theorem relations_le_ker_mul (X : Scheme.{u}) (T : Set X) :
    TriangulatedK0.relations
        (RingedSpace.ModuleDerived.PerfectSupportedOn T) ≤
      (FreeAbelianGroup.lift fun K :
          RingedSpace.ModuleDerived.PerfectSupportedOn T ↦ mulOf X T K).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨⟨Δ, hΔ⟩, rfl⟩
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro L
  let P := RingedSpace.ModuleDerived.perfectSupportedOn (X := X.toRingedSpace) T
  let F := P.lift (P.ι ⋙ DerivedCategory.DerivedTensor.Right.functor L.obj)
    (fun K ↦ (tensorObj X T K L).property)
  have hF := F.map_distinguished Δ hΔ
  have hrel : TriangulatedK0.relation P.FullSubcategory (F.mapTriangle.obj Δ) ∈
      TriangulatedK0.relations P.FullSubcategory :=
    AddSubgroup.subset_closure ⟨⟨F.mapTriangle.obj Δ, hF⟩, rfl⟩
  have hzero := (QuotientAddGroup.eq_zero_iff _).mpr hrel
  simpa [TriangulatedK0.relation, TriangulatedK0.of, F, ObjectProperty.lift,
    tensorObj, K0.tensorObj, mulOf, TriangulatedK0.lift] using hzero

/-- The tensor-induced biadditive multiplication on supported perfect `K₀`. -/
noncomputable def mul (X : Scheme.{u}) (T : Set X) :
    K0WithSupport X T →+ K0WithSupport X T →+ K0WithSupport X T :=
  TriangulatedK0.lift (mulOf X T) (relations_le_ker_mul X T)

/-- Multiplication of supported-perfect generators is represented by derived tensor product. -/
theorem mul_of (X : Scheme.{u}) (T : Set X)
    (K L : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    mul X T (TriangulatedK0.of K) (TriangulatedK0.of L) =
      TriangulatedK0.of (tensorObj X T K L) := by
  simp [mul, mulOf, TriangulatedK0.lift, TriangulatedK0.of]

/-- Multiplication on supported perfect `K₀` is the tensor-induced biadditive operation. -/
noncomputable instance instMul (X : Scheme.{u}) (T : Set X) :
    Mul (K0WithSupport X T) :=
  ⟨fun x y ↦ mul X T x y⟩

/-- Derived tensor multiplication on supported perfect `K₀` is associative. -/
theorem mul_assoc_axiom (X : Scheme.{u}) (T : Set X)
    (a b c : K0WithSupport X T) : a * b * c = a * (b * c) := by
  have h : (mul X T).compr₂ (mul X T) =
      ((AddMonoidHom.compHom.comp (mul X T)).compl₂ (mul X T)) := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro K
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro L
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro M
    change mul X T (mul X T (TriangulatedK0.of K) (TriangulatedK0.of L))
        (TriangulatedK0.of M) =
      mul X T (TriangulatedK0.of K)
        (mul X T (TriangulatedK0.of L) (TriangulatedK0.of M))
    rw [mul_of, mul_of, mul_of, mul_of]
    exact tensorObj_class_assoc X T K L M
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) b) c

/-- Derived tensor multiplication on supported perfect `K₀` is commutative. -/
theorem mul_comm_axiom (X : Scheme.{u}) (T : Set X)
    (a b : K0WithSupport X T) : a * b = b * a := by
  have h : mul X T = (mul X T).flip := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro K
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro L
    change mul X T (TriangulatedK0.of K) (TriangulatedK0.of L) =
      mul X T (TriangulatedK0.of L) (TriangulatedK0.of K)
    rw [mul_of, mul_of]
    exact tensorObj_class_comm X T K L
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- Derived tensor multiplication distributes over addition on the right. -/
theorem mul_add_axiom (X : Scheme.{u}) (T : Set X)
    (a b c : K0WithSupport X T) : a * (b + c) = a * b + a * c := by
  exact (mul X T a).map_add b c

/-- Derived tensor multiplication distributes over addition on the left. -/
theorem add_mul_axiom (X : Scheme.{u}) (T : Set X)
    (a b c : K0WithSupport X T) : (a + b) * c = a * c + b * c := by
  exact congrArg (fun f : K0WithSupport X T →+ K0WithSupport X T ↦ f c)
    ((mul X T).map_add a b)

/-- Zero is absorbing on the left for derived tensor multiplication. -/
theorem zero_mul_axiom (X : Scheme.{u}) (T : Set X) (a : K0WithSupport X T) :
    0 * a = 0 := by
  exact congrArg (fun f : K0WithSupport X T →+ K0WithSupport X T ↦ f a)
    (mul X T).map_zero

/-- Zero is absorbing on the right for derived tensor multiplication. -/
theorem mul_zero_axiom (X : Scheme.{u}) (T : Set X) (a : K0WithSupport X T) :
    a * 0 = 0 := by
  exact (mul X T a).map_zero

/-- The canonical nonunital commutative-ring structure on supported perfect `K₀`. -/
noncomputable instance instNonUnitalCommRing (X : Scheme.{u}) (T : Set X) :
    NonUnitalCommRing (K0WithSupport X T) where
  toNonUnitalRing := {
    toAddCommGroup := inferInstance
    mul := fun a b ↦ mul X T a b
    mul_assoc := mul_assoc_axiom X T
    left_distrib := mul_add_axiom X T
    right_distrib := add_mul_axiom X T
    zero_mul := zero_mul_axiom X T
    mul_zero := mul_zero_axiom X T }
  mul_comm := mul_comm_axiom X T

/-- Forgetting support preserves tensor-induced multiplication. -/
theorem forget_map_mul (X : Scheme.{u}) (T : Set X)
    (a b : K0WithSupport X T) :
    forget X T (a * b) = forget X T a * forget X T b := by
  have h : (mul X T).compr₂ (forget X T) =
      ((K0.mul X).comp (forget X T)).compl₂ (forget X T) := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro K
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro L
    change forget X T (mul X T (TriangulatedK0.of K) (TriangulatedK0.of L)) =
      K0.mul X (forget X T (TriangulatedK0.of K))
        (forget X T (TriangulatedK0.of L))
    simp [mul, mulOf, forget, K0.mul, K0.mulOf,
      TriangulatedK0.lift, TriangulatedK0.of, tensorObj, K0.tensorObj]
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The comparison from supported perfect `K₀` to ordinary perfect `K₀` as a nonunital ring
homomorphism. -/
noncomputable def toK0NonUnitalRingHom (X : Scheme.{u}) (T : Set X) :
    K0WithSupport X T →ₙ+* K0 X where
  toFun := forget X T
  map_mul' := forget_map_mul X T
  map_zero' := (forget X T).map_zero
  map_add' := (forget X T).map_add

/-- The nonunital ring comparison sends a supported-perfect generator to its ordinary perfect
class. -/
theorem toK0NonUnitalRingHom_of (X : Scheme.{u}) (T : Set X)
    (K : RingedSpace.ModuleDerived.PerfectSupportedOn T) :
    toK0NonUnitalRingHom X T (TriangulatedK0.of K) =
      TriangulatedK0.of
        (⟨K.obj, K.property.1⟩ :
          RingedSpace.ModuleDerived.Perfect) := by
  change forget X T (TriangulatedK0.of K) = _
  simp [forget, TriangulatedK0.lift, TriangulatedK0.of]

end AlgebraicGeometry.Scheme.K0WithSupport
