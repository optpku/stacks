module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat
public import ReasLib.CategoryTheory.Pretriangulated.K0.Additivity

/-!
# The ring structure on the Grothendieck group of vector bundles

Tensor product gives the Grothendieck group of finite locally free modules on a scheme its
canonical commutative-ring structure, and the comparison with perfect-complex `K₀` is a ring
homomorphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

/-- The tensor product of two finite locally free modules. -/
noncomputable def tensorObj (X : Scheme.{u})
    (E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨CategoryTheory.MonoidalCategory.tensorObj E.obj F.obj,
    @SheafOfModules.IsFiniteLocallyFree.tensor _ _ _ _ _ _ _ _ _
      E.obj F.obj E.property F.property⟩

/-- The underlying module of `VectorBundleK0.tensorObj` is the ordinary tensor product. -/
theorem tensorObj_obj (X : Scheme.{u})
    (E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (tensorObj X E F).obj =
      CategoryTheory.MonoidalCategory.tensorObj E.obj F.obj := rfl

/-- The finite locally free structure module. -/
noncomputable def unitObject (X : Scheme.{u}) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨(SheafOfModules.unit X.toRingedSpace.ringCatSheaf : X.Modules),
    inferInstance⟩

/-- The underlying module of `VectorBundleK0.unitObject` is the structure module. -/
theorem unitObject_obj (X : Scheme.{u}) :
    (unitObject X).obj =
      (SheafOfModules.unit X.toRingedSpace.ringCatSheaf : X.Modules) := rfl

private theorem addHom_ext (X : Scheme.{u}) {M : Type*} [AddCommGroup M]
    {p q : VectorBundleK0 X →+ M}
    (h : ∀ E, p (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
        q (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E)) : p = q := by
  apply QuotientAddGroup.addMonoidHom_ext
  exact FreeAbelianGroup.lift_ext _ _ h

private theorem class_eq_of_iso (X : Scheme.{u})
    {E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)}
    (e : E.obj ≅ F.obj) :
    ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) F := by
  let Z : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
    ⟨SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}, inferInstance⟩
  have hZ : CategoryTheory.Limits.IsZero Z.obj := by
    apply (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2
    apply (SheafOfModules.freeHomEquiv Z.obj).injective
    exact Subsingleton.elim _ _
  exact ObjectProperty.GrothendieckGroup.of_iso Z hZ (ObjectProperty.isoMk _ e)

/-- Tensoring with a fixed vector bundle kills the exact-sequence relations in the other
variable. -/
theorem relations_le_ker_mulOf (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ≤
      (FreeAbelianGroup.lift fun F : ObjectProperty.FullSubcategory
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ↦
        ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
          (tensorObj X E F)).ker := by
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  let P : ObjectProperty X.Modules := SheafOfModules.IsFiniteLocallyFree
  letI : SheafOfModules.IsFiniteLocallyFree E.obj := E.property
  let ST : ShortComplex P.FullSubcategory := ShortComplex.mk
    (X₁ := tensorObj X E S.X₁) (X₂ := tensorObj X E S.X₂) (X₃ := tensorObj X E S.X₃)
    (ObjectProperty.homMk ((tensorLeft E.obj).map S.f.hom))
    (ObjectProperty.homMk ((tensorLeft E.obj).map S.g.hom)) (by
      apply ObjectProperty.hom_ext
      change (tensorLeft E.obj).map S.f.hom ≫ (tensorLeft E.obj).map S.g.hom = 0
      rw [← Functor.map_comp]
      change (tensorLeft E.obj).map (S.f ≫ S.g).hom = 0
      rw [S.zero]
      exact (tensorLeft E.obj).map_zero _ _)
  change (FreeAbelianGroup.lift _) (FreeAbelianGroup.of S.X₂ -
    FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) = 0
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  have h := ObjectProperty.GrothendieckGroup.of_shortExact ST
    (by exact hS.map_of_exact (tensorLeft E.obj))
  change ObjectProperty.GrothendieckGroup.of P (tensorObj X E S.X₂) =
    ObjectProperty.GrothendieckGroup.of P (tensorObj X E S.X₁) +
      ObjectProperty.GrothendieckGroup.of P (tensorObj X E S.X₃) at h
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr h)

/-- Multiplication by the class of a fixed finite locally free module. -/
noncomputable def mulOf (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    VectorBundleK0 X →+ VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.lift
    (fun F ↦ ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (tensorObj X E F))
    (relations_le_ker_mulOf X E)

/-- `VectorBundleK0.mulOf` sends a generator to its tensor-product class. -/
theorem mulOf_of (X : Scheme.{u})
    (E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    mulOf X E (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) F) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (tensorObj X E F) := by
  exact FreeAbelianGroup.lift_apply_of _ F

/-- Vector-bundle classes defining `VectorBundleK0.mulOf` kill the exact-sequence relations. -/
theorem relations_le_ker_mul (X : Scheme.{u}) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ≤
      (FreeAbelianGroup.lift fun E : ObjectProperty.FullSubcategory
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ↦ mulOf X E).ker := by
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  change (FreeAbelianGroup.lift (mulOf X)) (FreeAbelianGroup.of S.X₂ -
    FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) = 0
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  apply addHom_ext X
  intro F
  change mulOf X S.X₂ _ - mulOf X S.X₁ _ - mulOf X S.X₃ _ = 0
  rw [mulOf_of, mulOf_of, mulOf_of]
  rw [class_eq_of_iso X (E := tensorObj X S.X₂ F) (F := tensorObj X F S.X₂)
      (β_ S.X₂.obj F.obj),
    class_eq_of_iso X (E := tensorObj X S.X₁ F) (F := tensorObj X F S.X₁)
      (β_ S.X₁.obj F.obj),
    class_eq_of_iso X (E := tensorObj X S.X₃ F) (F := tensorObj X F S.X₃)
      (β_ S.X₃.obj F.obj)]
  have h := relations_le_ker_mulOf X F
    (ObjectProperty.GrothendieckGroup.relation_mem_relations _ S hS)
  change (FreeAbelianGroup.lift _) (FreeAbelianGroup.of S.X₂ -
    FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) = 0 at h
  simpa only [map_sub, FreeAbelianGroup.lift_apply_of] using h

/-- The biadditive multiplication on vector-bundle `K₀`, induced by tensor product. -/
noncomputable def mul (X : Scheme.{u}) :
    VectorBundleK0 X →+ VectorBundleK0 X →+ VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.lift (mulOf X) (relations_le_ker_mul X)

/-- Multiplication of vector-bundle generators is represented by tensor product. -/
theorem mul_of (X : Scheme.{u})
    (E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    mul X
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E)
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) F) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (tensorObj X E F) := by
  change (FreeAbelianGroup.lift (mulOf X)
    (FreeAbelianGroup.of E)) _ = _
  rw [FreeAbelianGroup.lift_apply_of]
  exact mulOf_of X E F

/-- Multiplication on `VectorBundleK0 X` is induced by tensor product. -/
noncomputable instance instMul (X : Scheme.{u}) : Mul (VectorBundleK0 X) :=
  ⟨fun x y ↦ mul X x y⟩

/-- The unit on `VectorBundleK0 X` is the class of the structure module. -/
noncomputable instance instOne (X : Scheme.{u}) : One (VectorBundleK0 X) :=
  ⟨ObjectProperty.GrothendieckGroup.of
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (unitObject X)⟩

/-- Tensor multiplication on `VectorBundleK0 X` is associative. -/
theorem mul_assoc_axiom (X : Scheme.{u}) (a b c : VectorBundleK0 X) :
    a * b * c = a * (b * c) := by
  have h : (mul X).compr₂ ((mul X).flip c) =
      (mul X).compl₂ ((mul X).flip c) := by
    apply addHom_ext X
    intro E
    apply addHom_ext X
    intro F
    have hEF : mul X (ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (tensorObj X E F)) =
        (mul X (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E)).comp
          (mul X (ObjectProperty.GrothendieckGroup.of
            (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) F)) := by
      apply addHom_ext X
      intro G
      simp only [AddMonoidHom.comp_apply, mul_of]
      exact class_eq_of_iso X (α_ E.obj F.obj G.obj)
    simpa only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.flip_apply, mul_of, AddMonoidHom.comp_apply] using
      DFunLike.congr_fun hEF c
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- Tensor multiplication on `VectorBundleK0 X` is commutative. -/
theorem mul_comm_axiom (X : Scheme.{u}) (a b : VectorBundleK0 X) : a * b = b * a := by
  have h : mul X = (mul X).flip := by
    apply addHom_ext X
    intro E
    apply addHom_ext X
    intro F
    simp only [AddMonoidHom.flip_apply, mul_of]
    exact class_eq_of_iso X (β_ E.obj F.obj)
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The structure-module class is a left unit for vector-bundle multiplication. -/
theorem one_mul_axiom (X : Scheme.{u}) (a : VectorBundleK0 X) : 1 * a = a := by
  have h : mul X 1 = AddMonoidHom.id (VectorBundleK0 X) := by
    apply addHom_ext X
    intro E
    change mul X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (unitObject X)) _ = _
    rw [mul_of]
    exact class_eq_of_iso X
      (tensorIso (SheafOfModules.RingedSite.unitIsoTensorUnit
        (𝒪 := X.toRingedSpace.sheaf)) (Iso.refl E.obj) ≪≫ λ_ E.obj)
  exact DFunLike.congr_fun h a

/-- Tensor multiplication on `VectorBundleK0 X` distributes over addition. -/
theorem mul_add_axiom (X : Scheme.{u}) (a b c : VectorBundleK0 X) :
    a * (b + c) = a * b + a * c :=
  (mul X a).map_add b c

/-- The canonical commutative-ring structure on vector-bundle `K₀`. -/
noncomputable instance instCommRing (X : Scheme.{u}) : CommRing (VectorBundleK0 X) :=
  CommRing.ofMinimalAxioms add_assoc zero_add neg_add_cancel
    (mul_assoc_axiom X) (mul_comm_axiom X) (one_mul_axiom X) (mul_add_axiom X)

/-- The multiplicative unit in `VectorBundleK0 X` is the structure-module class. -/
theorem one_eq (X : Scheme.{u}) :
    (1 : VectorBundleK0 X) = ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (unitObject X) := rfl

/-- The additive comparison preserves the multiplicative unit. -/
theorem toK0_map_one (X : Scheme.{u}) : toK0 X 1 = 1 := by
  exact FreeAbelianGroup.lift_apply_of _ (unitObject X)

private theorem singleZero_isKFlat (X : Scheme.{u}) (E : X.Modules)
    [SheafOfModules.IsFiniteLocallyFree E] :
    (CochainComplex.IsKFlat.singleZero E).IsKFlat := by
  letI : SheafOfModules.IsFlat (X := X.toRingedSpace) E := ⟨fun x ↦ by
    letI := SheafOfModules.IsFiniteLocallyFree.moduleStalkProjective
      (X := X.toRingedSpace) E x
    exact Module.Flat.of_projective⟩
  have hFlat := SheafOfModules.IsFlat.ringedSite (X := X.toRingedSpace) E
  letI : Limits.PreservesFiniteLimits (tensorRight E) := hFlat.exact_tensor.1
  letI : Limits.PreservesFiniteColimits (tensorRight E) := hFlat.exact_tensor.2
  letI := Functor.preservesHomologyOfExact (tensorRight E)
  intro M _ hM n
  have hm : (((tensorRight E).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).ExactAt n :=
    (hM n).map (tensorRight E)
  exact hm.of_iso (CochainComplex.IsKFlat.tensorSingleZeroIso M E).symm

/-- The additive comparison preserves tensor-induced multiplication. -/
theorem toK0_map_mul (X : Scheme.{u}) (a b : VectorBundleK0 X) :
    toK0 X (a * b) = toK0 X a * toK0 X b := by
  have h : (mul X).compr₂ (toK0 X) =
      ((K0.mul X).comp (toK0 X)).compl₂ (toK0 X) := by
    apply addHom_ext X
    intro E
    apply addHom_ext X
    intro F
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply]
    rw [mul_of, toK0_of, toK0_of, toK0_of, K0.mul_of]
    letI := RingedSpace.ModuleDerived.modulesHasKFlatResolutions X.toRingedSpace
    letI : SheafOfModules.IsFiniteLocallyFree E.obj := E.property
    letI : SheafOfModules.IsFiniteLocallyFree F.obj := F.property
    -- Eliminate the comparison's existence only into this equality of classes.
    obtain ⟨e, _⟩ := DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight
      ((toPerfect X).obj F).obj
    apply TriangulatedK0.of_iso
    refine ObjectProperty.isoMk _ ?_
    exact
      ((DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ _).mapIso
        (CochainComplex.IsKFlat.singleZeroTensorIso E.obj F.obj)).symm ≪≫
      (RingedSpace.ModuleDerived.Tensor.tensorModelIsoOfComplex X.toRingedSpace
        (CochainComplex.IsKFlat.singleZero E.obj) (CochainComplex.IsKFlat.singleZero F.obj)
        (singleZero_isKFlat X E.obj) (singleZero_isKFlat X F.obj)).symm ≪≫
      (e.app ((toPerfect X).obj E).obj).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- The comparison from vector-bundle `K₀` to perfect-complex `K₀` as a ring homomorphism. -/
noncomputable def toK0RingHom (X : Scheme.{u}) : VectorBundleK0 X →+* K0 X where
  toFun := toK0 X
  map_one' := toK0_map_one X
  map_mul' := toK0_map_mul X
  map_zero' := (toK0 X).map_zero
  map_add' := (toK0 X).map_add

/-- The additive part of `toK0RingHom` is the canonical comparison map. -/
theorem toK0RingHom_toAddMonoidHom (X : Scheme.{u}) :
    (toK0RingHom X).toAddMonoidHom = toK0 X := rfl

/-- The ring comparison preserves vector-bundle generators. -/
theorem toK0RingHom_of (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    toK0RingHom X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      TriangulatedK0.of ((toPerfect X).obj E) := by
  change toK0 X (ObjectProperty.GrothendieckGroup.of
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) = _
  exact FreeAbelianGroup.lift_apply_of _ E

end AlgebraicGeometry.Scheme.VectorBundleK0
