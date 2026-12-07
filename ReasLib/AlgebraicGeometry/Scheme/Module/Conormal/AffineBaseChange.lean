module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.RingTheory.Ideal.CotangentBaseChange

/-!
# Affine base change for conormal sheaves

This file fixes the affine chart used to compare the scheme conormal map with the
ideal-theoretic cotangent base-change map.  The square is built from the quotient maps and the
canonical tensor-product inclusions; no choice of an affine presentation is involved.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Hom.Conormal
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]
variable (I : Ideal S)

/-- The canonical inclusion of the old ambient ring into the tensor-product ambient ring. -/
abbrev affineBaseChangeAmbientRingHom : S →+* T ⊗[R] S :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The extended ideal in the tensor-product ambient ring. -/
abbrev affineBaseChangeIdeal : Ideal (T ⊗[R] S) :=
  I.map (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S))

/-- The quotient ring map on the closed charts in the affine base-change square. -/
noncomputable def affineBaseChangeQuotientMap :
    S ⧸ I →+* (T ⊗[R] S) ⧸ affineBaseChangeIdeal I :=
  Ideal.Quotient.lift I
    ((Ideal.Quotient.mk (affineBaseChangeIdeal I)).comp
      (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S)))
    (by
      intro x hx
      apply (Ideal.Quotient.eq_zero_iff_mem).2
      exact Ideal.mem_map_of_mem
        (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S)) hx)

@[simp]
theorem affineBaseChangeQuotientMap_mk (x : S) :
    affineBaseChangeQuotientMap I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (R := T ⊗[R] S) (affineBaseChangeIdeal I)
        (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S) x) := by
  apply Ideal.Quotient.lift_mk

/-- The affine ambient scheme in the base-change chart. -/
abbrev affineBaseChangeAmbient : Scheme :=
  Spec (CommRingCat.of (T ⊗[R] S))

/-- The old ambient scheme in the affine base-change chart. -/
abbrev affineBaseChangeOldAmbient : Scheme := Spec (CommRingCat.of S)

/-- The old closed scheme in the affine base-change chart. -/
abbrev affineBaseChangeOldClosed : Scheme := Spec (CommRingCat.of (S ⧸ I))

/-- The new closed scheme in the affine base-change chart. -/
abbrev affineBaseChangeClosed : Scheme :=
  Spec (CommRingCat.of ((T ⊗[R] S) ⧸ affineBaseChangeIdeal I))

/-- The ambient arrow of the affine base-change square. -/
noncomputable def affineBaseChangeAmbientMap :
    affineBaseChangeAmbient (R := R) (T := T) (S := S) ⟶
      affineBaseChangeOldAmbient (S := S) :=
  let h : CommRingCat.of S ⟶ CommRingCat.of (T ⊗[R] S) :=
    CommRingCat.ofHom (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S))
  Spec.map h

/-- The old closed immersion in the affine base-change square. -/
noncomputable def affineBaseChangeOldClosedMap :
    affineBaseChangeOldClosed I ⟶ affineBaseChangeOldAmbient (S := S) :=
  let h : CommRingCat.of S ⟶ CommRingCat.of (S ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  Spec.map h

/-- The new closed immersion in the affine base-change square. -/
noncomputable def affineBaseChangeClosedMap :
    affineBaseChangeClosed (R := R) (T := T) (S := S) I ⟶
      affineBaseChangeAmbient (R := R) (T := T) (S := S) :=
  let h : CommRingCat.of (T ⊗[R] S) ⟶
      CommRingCat.of ((T ⊗[R] S) ⧸ affineBaseChangeIdeal I) :=
    CommRingCat.ofHom
      (Ideal.Quotient.mk (R := T ⊗[R] S) (affineBaseChangeIdeal I))
  Spec.map h

/-- The closed arrow of the affine base-change square. -/
noncomputable def affineBaseChangeClosedMapToOld :
    affineBaseChangeClosed (R := R) (T := T) (S := S) I ⟶
      affineBaseChangeOldClosed I :=
  let h : CommRingCat.of (S ⧸ I) ⟶
      CommRingCat.of ((T ⊗[R] S) ⧸ affineBaseChangeIdeal I) :=
    CommRingCat.ofHom (affineBaseChangeQuotientMap I)
  Spec.map h

/-- The quotient-map triangle defining the affine base-change square. -/
theorem affineBaseChangeQuotientMap_comm :
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
        CommRingCat.ofHom (affineBaseChangeQuotientMap I) =
      CommRingCat.ofHom (affineBaseChangeAmbientRingHom (R := R) (T := T) (S := S)) ≫
        CommRingCat.ofHom
          (Ideal.Quotient.mk (R := T ⊗[R] S) (affineBaseChangeIdeal I)) := by
  ext x
  exact affineBaseChangeQuotientMap_mk I x

/-- The actual cartesian affine square of quotient schemes. -/
theorem affineBaseChangeSquare :
    IsPullback
      (affineBaseChangeClosedMapToOld (R := R) (T := T) I)
      (affineBaseChangeClosedMap (R := R) (T := T) I)
      (affineBaseChangeOldClosedMap I)
      (affineBaseChangeAmbientMap (R := R) (T := T) (S := S)) := by
  sorry

abbrev affineBaseChangeQuotient (I : Ideal S) : Type u :=
  (T ⊗[R] S) ⧸ affineBaseChangeIdeal I

noncomputable instance affineBaseChangeQuotientAlgebra :
    Algebra R (affineBaseChangeQuotient (R := R) (T := T) I) :=
  Ideal.Quotient.algebra R

noncomputable instance affineBaseChangeQuotientTAlgebra :
    Algebra T (affineBaseChangeQuotient (R := R) (T := T) I) :=
  Ideal.Quotient.algebra T

abbrev affineBaseChangeSourceSections : ModuleCat (affineBaseChangeQuotient (R := R) (T := T) I) :=
  (AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of (affineBaseChangeQuotient (R := R) (T := T) I))).obj
    ((Scheme.Modules.pullback
      (affineBaseChangeClosedMapToOld (R := R) (T := T) I)).obj
      (Scheme.Hom.conormalSheaf (affineBaseChangeOldClosedMap I)))

noncomputable instance affineBaseChangeSourceSectionsModule :
    Module R (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  Module.compHom _
    (algebraMap R (affineBaseChangeQuotient (R := R) (T := T) I))

noncomputable instance affineBaseChangeSourceSectionsTModule :
    Module T (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  Module.compHom _
    (algebraMap T (affineBaseChangeQuotient (R := R) (T := T) I))

noncomputable instance affineBaseChangeSourceSectionsScalarTower :
    IsScalarTower R T
      (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev affineBaseChangeTargetSections : ModuleCat (affineBaseChangeQuotient (R := R) (T := T) I) :=
  (AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of (affineBaseChangeQuotient (R := R) (T := T) I))).obj
    (Scheme.Hom.conormalSheaf
      (affineBaseChangeClosedMap (R := R) (T := T) I))

noncomputable instance affineBaseChangeTargetSectionsTModule :
    Module T (affineBaseChangeTargetSections (R := R) (T := T) I : Type u) :=
  Module.compHom _
    (algebraMap T (affineBaseChangeQuotient (R := R) (T := T) I))

noncomputable def affineBaseChangeGlobalConormalMap :
    affineBaseChangeSourceSections (R := R) (T := T) I ⟶
      affineBaseChangeTargetSections (R := R) (T := T) I :=
  (AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of (affineBaseChangeQuotient (R := R) (T := T) I))).map
    (Scheme.Hom.Conormal.map
      (affineBaseChangeSquare (R := R) (T := T) I).toCommSq)

noncomputable def affineBaseChangeSourceAddMap :
    I.Cotangent →+
      (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  let qadd : I.Cotangent →+
      (Scheme.Hom.conormalSheaf (affineBaseChangeOldClosedMap I)).globalSections :=
    { toFun := fun x =>
        (show (Scheme.Hom.conormalSheaf (affineBaseChangeOldClosedMap I)).globalSections from
          (ConcreteCategory.hom (quotientMapCotangentToSections I)) x)
      map_zero' := by
        change (ConcreteCategory.hom (quotientMapCotangentToSections I)) 0 = 0
        exact (ConcreteCategory.hom (quotientMapCotangentToSections I)).map_zero
      map_add' := by
        intro x y
        change (ConcreteCategory.hom (quotientMapCotangentToSections I)) (x + y) = _
        exact (ConcreteCategory.hom (quotientMapCotangentToSections I)).map_add x y }
  (ConcreteCategory.hom
      (Scheme.Modules.globalSectionsPullback
        (affineBaseChangeClosedMapToOld (R := R) (T := T) I)
        (Scheme.Hom.conormalSheaf (affineBaseChangeOldClosedMap I)))).comp qadd

theorem affineBaseChangeSourceAddMap_smul (r : R) (x : I.Cotangent) :
    affineBaseChangeSourceAddMap (R := R) (T := T) I (r • x) =
      (algebraMap R (affineBaseChangeQuotient (R := R) (T := T) I) r) •
        affineBaseChangeSourceAddMap (R := R) (T := T) I x := by
  sorry

noncomputable def affineBaseChangeSourceLinear :
    I.Cotangent →ₗ[R]
      (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  { toFun := affineBaseChangeSourceAddMap (R := R) (T := T) I
    map_add' := (affineBaseChangeSourceAddMap (R := R) (T := T) I).map_add
    map_smul' := affineBaseChangeSourceAddMap_smul (R := R) (T := T) I }

noncomputable def affineBaseChangeSourceTensorMap :
    TensorProduct R T I.Cotangent →ₗ[T]
      (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) :=
  LinearMap.liftBaseChange T (affineBaseChangeSourceLinear (R := R) (T := T) I)

noncomputable def affineBaseChangeTargetInverse :
    affineBaseChangeTargetSections (R := R) (T := T) I ⟶
      ModuleCat.of (affineBaseChangeQuotient (R := R) (T := T) I)
        (affineBaseChangeIdeal (R := R) (T := T) I).Cotangent := by
  letI : IsIso
      (quotientMapCotangentToSections
        (affineBaseChangeIdeal (R := R) (T := T) I)) :=
    quotientMapCotangentToSections_isIso
      (affineBaseChangeIdeal (R := R) (T := T) I)
  exact (asIso (quotientMapCotangentToSections
    (affineBaseChangeIdeal (R := R) (T := T) I))).inv

theorem affineBaseChangeTargetInverse_smul (r : T)
    (x : affineBaseChangeTargetSections (R := R) (T := T) I) :
    (ConcreteCategory.hom
      (affineBaseChangeTargetInverse (R := R) (T := T) I)) (r • x) =
      r • (ConcreteCategory.hom
        (affineBaseChangeTargetInverse (R := R) (T := T) I)) x := by
  sorry

theorem affineBaseChangeGlobalConormalMap_smul (r : T)
    (x : affineBaseChangeSourceSections (R := R) (T := T) I) :
    (ConcreteCategory.hom (affineBaseChangeGlobalConormalMap
      (R := R) (T := T) I)) (r • x) =
      r • (ConcreteCategory.hom (affineBaseChangeGlobalConormalMap
        (R := R) (T := T) I)) x := by
  sorry

noncomputable def affineBaseChangeTransportedMap :
    TensorProduct R T I.Cotangent →ₗ[T]
      (affineBaseChangeIdeal (R := R) (T := T) I).Cotangent := by
  let qInv :
      (affineBaseChangeTargetSections (R := R) (T := T) I : Type u) →ₗ[T]
        (affineBaseChangeIdeal (R := R) (T := T) I).Cotangent :=
    { toFun := fun x ↦
        (ConcreteCategory.hom
          (affineBaseChangeTargetInverse (R := R) (T := T) I)) x
      map_add' := by
        intro x y
        exact (ConcreteCategory.hom
          (affineBaseChangeTargetInverse (R := R) (T := T) I)).map_add x y
      map_smul' := by
        intro r x
        exact affineBaseChangeTargetInverse_smul (R := R) (T := T) I r x }
  let m :
      (affineBaseChangeSourceSections (R := R) (T := T) I : Type u) →ₗ[T]
        (affineBaseChangeTargetSections (R := R) (T := T) I : Type u) :=
    { toFun := fun x ↦
        (ConcreteCategory.hom (affineBaseChangeGlobalConormalMap
          (R := R) (T := T) I)) x
      map_add' := by
        intro x y
        exact (ConcreteCategory.hom (affineBaseChangeGlobalConormalMap
          (R := R) (T := T) I)).map_add x y
      map_smul' := by
        intro r x
        exact affineBaseChangeGlobalConormalMap_smul (R := R) (T := T) I r x }
  exact qInv.comp (m.comp (affineBaseChangeSourceTensorMap (R := R) (T := T) I))

theorem affineBaseChangeTransportedMap_tmul (t : T) (x : I) :
    affineBaseChangeTransportedMap (R := R) (T := T) I
        (t ⊗ₜ[R] I.toCotangent x) =
      Ideal.tensorCotangentHom R T I (t ⊗ₜ[R] I.toCotangent x) := by
  sorry

theorem affineBaseChangeTransportedMap_eq_tensorCotangentHom :
    affineBaseChangeTransportedMap (R := R) (T := T) I =
      Ideal.tensorCotangentHom R T I := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t x =>
      obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
      exact affineBaseChangeTransportedMap_tmul (R := R) (T := T) I t x
  | add x y hx hy => simp [hx, hy]

end AlgebraicGeometry.Scheme.Hom.Conormal
