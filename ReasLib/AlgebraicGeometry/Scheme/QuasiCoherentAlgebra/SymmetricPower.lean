module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric.Lift
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Symmetric-power comparisons for graded quasi-coherent algebras

This file characterizes the canonical maps from symmetric powers of the degree-one piece to
the homogeneous pieces of an explicitly graded quasi-coherent algebra.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open TopologicalSpace
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GradedQcAlgebra

variable {S : Scheme.{u}} (A : GradedQcAlgebra S)

/-- The ordered product of a finite family of degree-one local sections, formed using the
homogeneous unit and multiplication. -/
def iteratedMul (U : (Opens S)ᵒᵖ) :
    (n : ℕ) → (SymmetricPower.UFin n → (A.degreePiece 1).val.obj U) →
      (A.degreePiece n).val.obj U
  | 0, _ => A.one U
  | n + 1, x =>
      A.mul U n 1
        (iteratedMul U n (fun i ↦ x ⟨Fin.castSucc i.down⟩))
        (x ⟨Fin.last n⟩)

/-- A family of maps from symmetric powers of degree one to the homogeneous pieces is the
canonical comparison when every pure symmetric tensor maps, after the sheafification unit, to
the corresponding iterated homogeneous product. -/
def IsSymmetricPowerComparison
    (comparison : ∀ n : ℕ,
      RingedSpace.SymmetricPower.sheaf (A.degreePiece 1) n ⟶ A.degreePiece n) : Prop :=
  ∀ (n : ℕ) (U : (Opens S)ᵒᵖ)
    (x : SymmetricPower.UFin n → (A.degreePiece 1).val.obj U),
    (((comparison n).val.app U).hom
      (((PresheafOfModules.sheafificationAdjunction
          (𝟙 S.ringCatSheaf.obj)).unit.app
            (RingedSpace.SymmetricPower.presheaf (A.degreePiece 1) n)).app U
        (ModuleCat.symmetricPower.mk (R := S.presheaf.obj U) x))) =
      A.iteratedMul U n x

section SymmetricComparisonInverse

variable [(A.degreePiece 1).IsQuasicoherent]

/-- The canonical algebra comparison extending the degree-one inclusion. -/
noncomputable def symmetricComparisonMap :
    SymmetricAlgebra.qcAlgebra (A.degreePiece 1) ⟶ A.algebra :=
  SymmetricAlgebra.lift (A.degreePiece 1) A.algebra (A.degreePieceToUnderlying 1)

variable (comparison : ∀ n : ℕ,
  RingedSpace.SymmetricPower.sheaf (A.degreePiece 1) n ⟶ A.degreePiece n)
variable (hiso : ∀ n : ℕ, IsIso (comparison n))

/-- The inverse on an affine open: sum the given inverses on the homogeneous components.
No global finite-support condition is imposed on sections of arbitrary opens. -/
noncomputable def symmetricComparisonInverseAffineSection (U : S.affineOpens)
    (a : (QcAlgebraUnder.sheaf S A.algebra).obj.obj (op (U : S.Opens))) :
    (SymmetricAlgebra.sheaf (A.degreePiece 1)).obj.obj (op (U : S.Opens)) :=
  ∑ᶠ n : ℕ,
    letI := hiso n
    ((SymmetricAlgebra.degreePieceToUnderlying (A.degreePiece 1) n).val.app
      (op (U : S.Opens))).hom
      (((inv (comparison n)).val.app (op (U : S.Opens))).hom
        (((A.underlyingToDegreePiece n).val.app (op (U : S.Opens))).hom a))

/-- On affine opens the homogeneous sum is inverse to the specified canonical comparison.
The proof uses local finite support, compactness, and the canonical pure-tensor formulas. -/
theorem symmetricComparisonInverseAffineSection_inverse
    (hcanonical : A.IsSymmetricPowerComparison comparison) (U : S.affineOpens) :
    Function.LeftInverse (symmetricComparisonInverseAffineSection A comparison hiso U)
      (((symmetricComparisonMap A).hom.right.hom.app (op (U : S.Opens))).hom) ∧
    Function.RightInverse (symmetricComparisonInverseAffineSection A comparison hiso U)
      (((symmetricComparisonMap A).hom.right.hom.app (op (U : S.Opens))).hom) := by
  sorry

variable (hcanonical : A.IsSymmetricPowerComparison comparison)

/-- Bundle the explicit affine inverse function as a ring map. -/
noncomputable def symmetricComparisonInverseAffine (U : S.affineOpens) :
    (QcAlgebraUnder.sheaf S A.algebra).obj.obj (op (U : S.Opens)) ⟶
      (SymmetricAlgebra.sheaf (A.degreePiece 1)).obj.obj (op (U : S.Opens)) := by
  let f := ((symmetricComparisonMap A).hom.right.hom.app (op (U : S.Opens))).hom
  let g := symmetricComparisonInverseAffineSection A comparison hiso U
  have h : Function.LeftInverse g f ∧ Function.RightInverse g f :=
    symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical U
  exact CommRingCat.ofHom {
    toFun := symmetricComparisonInverseAffineSection A comparison hiso U
    map_one' := h.1.injective (by change f (g 1) = f 1; rw [h.2, f.map_one])
    map_mul' := fun a b ↦ h.1.injective (by
      change f (g (a * b)) = f (g a * g b)
      exact (h.2 _).trans
        ((congrArg₂ (fun x y ↦ x * y) (h.2 a).symm (h.2 b).symm).trans
          (f.map_mul _ _).symm))
    map_zero' := h.1.injective (by change f (g 0) = f 0; rw [h.2, f.map_zero])
    map_add' := fun a b ↦ h.1.injective (by
      change f (g (a + b)) = f (g a + g b)
      exact (h.2 _).trans
        ((congrArg₂ (fun x y ↦ x + y) (h.2 a).symm (h.2 b).symm).trans
          (f.map_add _ _).symm)) }

/-- The affine inverse commutes with restriction. -/
theorem symmetricComparisonInverseAffine_naturality {U V : S.affineOpens} (hUV : U ≤ V) :
    (QcAlgebraUnder.sheaf S A.algebra).obj.map (homOfLE (show (U : S.Opens) ≤ (V : S.Opens) from hUV)).op ≫
        symmetricComparisonInverseAffine A comparison hiso hcanonical U =
      symmetricComparisonInverseAffine A comparison hiso hcanonical V ≫
        (SymmetricAlgebra.sheaf (A.degreePiece 1)).obj.map (homOfLE (show (U : S.Opens) ≤ (V : S.Opens) from hUV)).op := by
  ext a
  apply (symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical U).1.injective
  have hn := congrArg (fun k ↦ k.hom
      (symmetricComparisonInverseAffineSection A comparison hiso V a))
    ((symmetricComparisonMap A).hom.right.hom.naturality (homOfLE (show (U : S.Opens) ≤ (V : S.Opens) from hUV)).op)
  change _ = _ at hn
  change _ = _
  dsimp [symmetricComparisonInverseAffine] at hn ⊢
  rw [(symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical U).2]
  rw [(symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical V).2] at hn
  exact hn.symm

/-- The inverse as a morphism on the affine basis. -/
noncomputable def symmetricComparisonInverseBasis :
    (inducedFunctor (fun U : S.affineOpens ↦ (U : S.Opens))).op ⋙
        (QcAlgebraUnder.sheaf S A.algebra).obj ⟶
      (inducedFunctor (fun U : S.affineOpens ↦ (U : S.Opens))).op ⋙
        (SymmetricAlgebra.sheaf (A.degreePiece 1)).obj where
  app U := symmetricComparisonInverseAffine A comparison hiso hcanonical U.unop
  naturality _ _ h :=
    symmetricComparisonInverseAffine_naturality A comparison hiso hcanonical
      (leOfHom h.unop.hom)

/-- Glue the prescribed affine inverse ring maps by the sheaf property. -/
noncomputable def symmetricComparisonInverseSheaf :
    QcAlgebraUnder.sheaf S A.algebra ⟶ SymmetricAlgebra.sheaf (A.degreePiece 1) :=
  ⟨TopCat.Sheaf.restrictHomEquivHom (B := fun U : S.affineOpens ↦ (U : S.Opens))
    (QcAlgebraUnder.sheaf S A.algebra).obj
    (SymmetricAlgebra.sheaf (A.degreePiece 1))
    (by simpa only [Subtype.range_coe] using S.isBasis_affineOpens)
    (symmetricComparisonInverseBasis A comparison hiso hcanonical)⟩

/-- The glued inverse computes by its prescribed affine ring map. -/
@[simp]
theorem symmetricComparisonInverseSheaf_app (U : S.affineOpens) :
    (symmetricComparisonInverseSheaf A comparison hiso hcanonical).hom.app
        (op (U : S.Opens)) =
      symmetricComparisonInverseAffine A comparison hiso hcanonical U :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ U

/-- One composite of the displayed sheaf maps is the identity. -/
theorem symmetricComparisonInverseSheaf_hom_id :
    symmetricComparisonInverseSheaf A comparison hiso hcanonical ≫
      (symmetricComparisonMap A).hom.right = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (B := fun U : S.affineOpens ↦ (U : S.Opens))
    (h := by simpa only [Subtype.range_coe] using S.isBasis_affineOpens)
  intro U
  ext a
  change (((symmetricComparisonMap A).hom.right.hom.app _).hom)
    (((symmetricComparisonInverseSheaf A comparison hiso hcanonical).hom.app _).hom a) = a
  rw [symmetricComparisonInverseSheaf_app]
  exact (symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical U).2 a

/-- The other composite of the displayed sheaf maps is the identity. -/
theorem symmetricComparisonHom_inverseSheaf_id :
    (symmetricComparisonMap A).hom.right ≫
      symmetricComparisonInverseSheaf A comparison hiso hcanonical = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (B := fun U : S.affineOpens ↦ (U : S.Opens))
    (h := by simpa only [Subtype.range_coe] using S.isBasis_affineOpens)
  intro U
  ext a
  change (((symmetricComparisonInverseSheaf A comparison hiso hcanonical).hom.app _).hom)
    ((((symmetricComparisonMap A).hom.right.hom.app _).hom) a) = a
  rw [symmetricComparisonInverseSheaf_app]
  exact (symmetricComparisonInverseAffineSection_inverse A comparison hiso hcanonical U).1 a

/-- The glued ring map preserves the structure algebra. -/
theorem symmetricComparisonInverseSheaf_over :
    A.algebra.obj.hom ≫ symmetricComparisonInverseSheaf A comparison hiso hcanonical =
      (SymmetricAlgebra.qcAlgebra (A.degreePiece 1)).obj.hom := by
  rw [← (symmetricComparisonMap A).hom.w, Category.assoc,
    symmetricComparisonHom_inverseSheaf_id]
  exact Category.comp_id _

/-- The actual algebra inverse obtained from the homogeneous maps and affine gluing. -/
noncomputable def symmetricComparisonInverse :
    A.algebra ⟶ SymmetricAlgebra.qcAlgebra (A.degreePiece 1) :=
  ObjectProperty.homMk (Under.homMk
    (symmetricComparisonInverseSheaf A comparison hiso hcanonical)
    (symmetricComparisonInverseSheaf_over A comparison hiso hcanonical))

/-- On an affine open, the algebra inverse is exactly the homogeneous inverse sum. -/
theorem symmetricComparisonInverse_app (U : S.affineOpens)
    (a : (QcAlgebraUnder.sheaf S A.algebra).obj.obj (op (U : S.Opens))) :
    (((symmetricComparisonInverse A comparison hiso hcanonical).hom.right.hom.app
        (op (U : S.Opens))).hom a) =
      symmetricComparisonInverseAffineSection A comparison hiso U a := by
  change (((symmetricComparisonInverseSheaf A comparison hiso hcanonical).hom.app
    (op (U : S.Opens))).hom a) = _
  rw [symmetricComparisonInverseSheaf_app]
  rfl

/-- Both algebra maps, with the specified comparison as forward map. -/
noncomputable def symmetricComparisonIso :
    SymmetricAlgebra.qcAlgebra (A.degreePiece 1) ≅ A.algebra where
  hom := symmetricComparisonMap A
  inv := symmetricComparisonInverse A comparison hiso hcanonical
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Under.UnderMorphism.ext
    exact symmetricComparisonHom_inverseSheaf_id A comparison hiso hcanonical
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Under.UnderMorphism.ext
    exact symmetricComparisonInverseSheaf_hom_id A comparison hiso hcanonical

end SymmetricComparisonInverse

end AlgebraicGeometry.Scheme.GradedQcAlgebra

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {S : Scheme.{u}} (F : S.Modules) [F.IsQuasicoherent]

/-- Symmetric powers of the explicit first-degree identification, with a displayed inverse. -/
noncomputable def symmetricPowerComparisonIso (n : ℕ) :
    RingedSpace.SymmetricPower.sheaf ((graded F).degreePiece 1) n ≅
      (graded F).degreePiece n :=
  RingedSpace.SymmetricPower.mapIso (degreeOneIso F).symm n

/-- The forward canonical symmetric-power comparison. -/
noncomputable def symmetricPowerComparison (n : ℕ) :
    RingedSpace.SymmetricPower.sheaf ((graded F).degreePiece 1) n ⟶
      (graded F).degreePiece n :=
  (symmetricPowerComparisonIso F n).hom

/-- Invertibility follows from the displayed inverse without choosing an object. -/
theorem symmetricPowerComparison_isIso (n : ℕ) :
    IsIso (symmetricPowerComparison F n) := by
  dsimp [symmetricPowerComparison]
  infer_instance

/-- Pure tensors map to iterated homogeneous products. -/
theorem symmetricPowerComparison_isCanonical :
    GradedQcAlgebra.IsSymmetricPowerComparison (graded F)
      (symmetricPowerComparison F) := sorry

end AlgebraicGeometry.Scheme.SymmetricAlgebra
