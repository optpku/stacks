module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.RationalMap.ComponentStalk
public import ReasLib.AlgebraicGeometry.Scheme.Variety.RationalMap
public import ReasLib.FieldTheory.Extension.Category

/-!
# Function fields of varieties and finitely generated extensions

This file relates varieties with dominant rational maps to finitely generated
field extensions through the function-field construction.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/- The function field carrier and the carrier of its bundled `CommAlgCat` object
   have the same ring operations; this identity equivalence transfers the field
   predicate to the bundled ring instance. -/
theorem functionFieldCommAlg_isField (X : SchemeOverField k) [Variety X] :
    IsField (↑(functionFieldCommAlg X)) := by
  let e : (↑(functionFieldCommAlg X)) ≃+* X.left.functionField :=
    { toFun := id
      invFun := id
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_mul' := by intro x y; rfl
      map_add' := by intro x y; rfl }
  exact e.toMulEquiv.isField (Field.toIsField _)

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry.VarietyDominantRationalMapCat

variable {k : Type u} [Field k]

/-- The function field of a variety, equipped with its finite-generation property. -/
noncomputable def functionFieldCatObject (X : VarietyDominantRationalMapCat k) :
    FinitelyGeneratedFieldExtension.Cat.{u, u} k :=
  ⟨SchemeOverField.functionFieldCommAlg X.obj,
    ⟨SchemeOverField.functionFieldCommAlg_isField X.obj,
      SchemeOverField.functionField_essFiniteType X.obj⟩⟩

/- The closed point of the source function-field spectrum is sent to the generic point. -/
theorem fromFunctionField_closedPoint_eq_genericPoint
    {X Y : VarietyDominantRationalMapCat k} (f : Hom X Y) :
    f.1.fromFunctionField (IsLocalRing.closedPoint X.obj.left.functionField) =
      genericPoint Y.obj.left := sorry

/-- The `k`-algebra map on function fields induced contravariantly by a dominant rational map. -/
noncomputable def functionFieldMap {X Y : VarietyDominantRationalMapCat k} (f : Hom X Y) :
    SchemeOverField.functionFieldCommAlg Y.obj ⟶
      SchemeOverField.functionFieldCommAlg X.obj :=
  -- Local instance justification (proof-local temporary data): the source and target
  -- `CommAlgCat` maps need their canonical `k`-algebra structures only while this map is built.
  letI := SchemeOverField.functionFieldAlgebra X.obj
  -- Local instance justification (proof-local temporary data): the source and target
  -- `CommAlgCat` maps need their canonical `k`-algebra structures only while this map is built.
  letI := SchemeOverField.functionFieldAlgebra Y.obj
  CommAlgCat.ofHom {
    toRingHom :=
      ((Y.obj.left.presheaf.stalkCongr
          (.of_eq (fromFunctionField_closedPoint_eq_genericPoint f).symm)).hom ≫
        Scheme.stalkClosedPointTo f.1.fromFunctionField).hom
    commutes' := by sorry
  }

/- The map on a rational map is the corresponding pullback on function fields. -/
@[simp]
theorem functionFieldMap_hom {X Y : VarietyDominantRationalMapCat k} (f : Hom X Y) :
    (functionFieldMap f).hom.toRingHom =
      ((Y.obj.left.presheaf.stalkCongr
          (.of_eq (fromFunctionField_closedPoint_eq_genericPoint f).symm)).hom ≫
        Scheme.stalkClosedPointTo f.1.fromFunctionField).hom :=
  rfl

/- The contravariant function-field functor on varieties and dominant rational maps. -/
noncomputable def functionFieldFunctor : VarietyDominantRationalMapCat k ⥤
    (FinitelyGeneratedFieldExtension.Cat.{u, u} k)ᵒᵖ where
  obj X := Opposite.op (functionFieldCatObject X)
  map f :=
    (ObjectProperty.homMk
      (X := functionFieldCatObject _) (Y := functionFieldCatObject _)
      (functionFieldMap f)).op
  map_id := by intros; sorry
  map_comp := by intros; sorry

@[simp]
theorem functionFieldFunctor_obj (X : VarietyDominantRationalMapCat k) :
    (functionFieldFunctor.obj X).unop = functionFieldCatObject X :=
  rfl

@[simp]
theorem functionFieldFunctor_map {X Y : VarietyDominantRationalMapCat k} (f : X ⟶ Y) :
    (functionFieldFunctor.map f).unop.hom = functionFieldMap f :=
  rfl

/-- An explicit subalgebra gives an affine scheme over `k`. No model is selected
from the finite-generation proof of `K`. -/
noncomputable def affineModel (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k)
    (A : Subalgebra k K.obj) : SchemeOverField k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- A finite-type subalgebra of a field gives a variety over `k`. -/
theorem affineModel_isVariety (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k)
    (A : Subalgebra k K.obj) [Algebra.FiniteType k A] :
    Variety (affineModel K A) := sorry

/-- The affine model of an explicit finite-type subalgebra, bundled as a variety. -/
noncomputable def affineModelObject (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k)
    (A : Subalgebra k K.obj) [Algebra.FiniteType k A] :
    VarietyDominantRationalMapCat k :=
  ⟨affineModel K A, affineModel_isVariety K A⟩

/-- A finitely generated extension has a finite-type subalgebra whose localization
at the elements invertible in the extension is the extension. Since `K` is a field
and `A` embeds in `K`, these are exactly the nonzero elements of `A`, so this is
its fraction field. The witness is used only in propositions. -/
theorem exists_affineModel_subalgebra (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k) :
    ∃ A : Subalgebra k K.obj, Algebra.FiniteType k A ∧
      IsLocalization ((IsUnit.submonoid K.obj).comap (algebraMap A K.obj)) K.obj := by
  obtain ⟨s, hs⟩ := K.property.2.cond
  exact ⟨Algebra.adjoin k (s : Set K.obj),
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet, hs⟩

/-- If the explicit finite-type subalgebra has fraction field `K`, its affine
model has function field isomorphic to `K` as a `k`-algebra. -/
theorem functionField_affineModel_equiv (K : FinitelyGeneratedFieldExtension.Cat.{u, u} k)
    (A : Subalgebra k K.obj) [Algebra.FiniteType k A]
    [IsLocalization ((IsUnit.submonoid K.obj).comap (algebraMap A K.obj)) K.obj] :
    Nonempty
      (SchemeOverField.functionFieldCommAlg (affineModelObject K A).obj ≅ K.obj) := sorry

/-- Essential surjectivity uses the existence of an affine model only inside Prop. -/
theorem functionFieldFunctor_essSurj :
    (functionFieldFunctor (k := k)).EssSurj := by
  constructor
  intro K
  obtain ⟨A, hA, hloc⟩ := exists_affineModel_subalgebra K.unop
  letI := hA
  letI := hloc
  obtain ⟨e⟩ := functionField_affineModel_equiv K.unop A
  exact ⟨affineModelObject K.unop A, ⟨(ObjectProperty.isoMk (FinitelyGeneratedFieldExtension.property k)
    (X := functionFieldCatObject (affineModelObject K.unop A)) (Y := K.unop) e).op.symm⟩⟩

/-- Full faithfulness of pullback on function fields. -/
theorem functionFieldFunctor_full_faithful :
    (functionFieldFunctor (k := k)).Full ∧
      (functionFieldFunctor (k := k)).Faithful := sorry

/-- Varieties and dominant rational maps correspond contravariantly to finitely
 generated field extensions. -/
theorem functionFieldFunctor_isEquivalence :
    (functionFieldFunctor (k := k)).IsEquivalence where
  full := functionFieldFunctor_full_faithful.1
  faithful := functionFieldFunctor_full_faithful.2
  essSurj := functionFieldFunctor_essSurj

end AlgebraicGeometry.VarietyDominantRationalMapCat
