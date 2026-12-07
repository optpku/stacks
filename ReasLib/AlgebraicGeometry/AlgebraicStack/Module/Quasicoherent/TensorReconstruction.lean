module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.TensorUnit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.AffineTensorPullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorFullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine

/-! # Reconstruction of absolute morphisms from tensor functors

Symmetric tensor functors on quasi-coherent modules of Noetherian algebraic stacks
with affine diagonal are realized by affine pullback. Compatibility and uniqueness
of already given realizations are available over arbitrary base schemes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits
open FiberedCategoryOver.Groupoids
open scoped Bicategory TensorProduct MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

/-- A natural isomorphism to affine pullback respects the canonical tensor and unit constraints. -/
def IsTensorPullbackIso {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X} (t : F ≅ tensorPullback f) : Prop :=
  (∀ M N : QCoh X,
      (Functor.Monoidal.μIso F M N).inv ≫
          ModuleCat.ofHom
            (TensorProduct.map (t.hom.app M).hom (t.hom.app N).hom) ≫
          tensorPullback_tensorInv f M N =
        t.hom.app (Fppf.tensor M N)) ∧
    t.hom.app (structureSheaf X) ≫ (tensorPullback_unit f).hom =
      (F.mapIso (structureSheafIsoTensorUnit X) ≪≫ (Functor.Monoidal.εIso F).symm).hom

/-- Tensor-pullback compatibility is precisely the tensor equation and the structure-sheaf unit equation. -/
theorem IsTensorPullbackIso.iff {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X} (t : F ≅ tensorPullback f) :
    IsTensorPullbackIso F t ↔
      (∀ M N : QCoh X,
          (Functor.Monoidal.μIso F M N).inv ≫
              ModuleCat.ofHom
                (TensorProduct.map (t.hom.app M).hom (t.hom.app N).hom) ≫
              tensorPullback_tensorInv f M N =
            t.hom.app (Fppf.tensor M N)) ∧
        t.hom.app (structureSheaf X) ≫ (tensorPullback_unit f).hom =
          (F.mapIso (structureSheafIsoTensorUnit X) ≪≫ (Functor.Monoidal.εIso F).symm).hom :=
  Iff.rfl

/-- The tensor-pullback compatibility predicate is the standard monoidal
naturality predicate for the comparison isomorphism. -/
theorem IsTensorPullbackIso.iff_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X} (t : F ≅ tensorPullback f) :
    IsTensorPullbackIso F t ↔ NatTrans.IsMonoidal t.hom := by
  constructor
  · intro h
    refine { unit := ?_, tensor := ?_ }
    · change (Functor.Monoidal.εIso F).hom ≫ t.hom.app (𝟙_ (QCoh X)) =
        tensorPullback_ε f
      have hunit : (Functor.Monoidal.εIso F).hom ≫
          F.map (structureSheafIsoTensorUnit X).inv ≫
          t.hom.app (structureSheaf X) = (tensorPullback_unit f).inv := by
        apply (cancel_mono (tensorPullback_unit f).hom).1
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [h.2]
        simp
      change (Functor.Monoidal.εIso F).hom ≫
          t.hom.app (𝟙_ (QCoh X)) =
        (tensorPullback_unit f).inv ≫
          (tensorPullback f).map (structureSheafIsoTensorUnit X).hom
      calc
        (Functor.Monoidal.εIso F).hom ≫ t.hom.app (𝟙_ (QCoh X)) =
            (Functor.Monoidal.εIso F).hom ≫
              F.map (structureSheafIsoTensorUnit X).inv ≫
              t.hom.app (structureSheaf X) ≫
              (tensorPullback f).map (structureSheafIsoTensorUnit X).hom := by
          have hn := congrArg
            (fun q ↦ (Functor.Monoidal.εIso F).hom ≫ q ≫
              (tensorPullback f).map (structureSheafIsoTensorUnit X).hom)
            (t.hom.naturality (structureSheafIsoTensorUnit X).inv)
          simpa [Category.assoc] using hn.symm
        _ = (tensorPullback_unit f).inv ≫
            (tensorPullback f).map (structureSheafIsoTensorUnit X).hom := by
          simpa [Category.assoc] using congrArg
            (fun q ↦ q ≫ (tensorPullback f).map
              (structureSheafIsoTensorUnit X).hom) hunit
    · intro M N
      change (Functor.Monoidal.μIso F M N).hom ≫
          t.hom.app (Fppf.tensor M N) =
        ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom
          (t.hom.app N).hom) ≫ tensorPullback_tensorInv f M N
      rw [← h.1 M N]
      simp
  · intro h
    refine ⟨?_, ?_⟩
    · intro M N
      change (Functor.Monoidal.μIso F M N).inv ≫
          ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom
            (t.hom.app N).hom) ≫ tensorPullback_tensorInv f M N =
        t.hom.app (Fppf.tensor M N)
      have ht : (Functor.Monoidal.μIso F M N).hom ≫
          t.hom.app (Fppf.tensor M N) =
        ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom
          (t.hom.app N).hom) ≫ tensorPullback_tensorInv f M N := by
        change (Functor.Monoidal.μIso F M N).hom ≫
            t.hom.app (M ⊗ N) =
          (t.hom.app M ⊗ₘ t.hom.app N) ≫
            Functor.LaxMonoidal.μ (tensorPullback f) M N
        exact h.tensor M N
      rw [← ht]
      simp
    · have hstd : (Functor.Monoidal.εIso F).hom ≫
          t.hom.app (𝟙_ (QCoh X)) = tensorPullback_ε f :=
        NatTrans.IsMonoidal.unit (τ := t.hom)
      change (Functor.Monoidal.εIso F).hom ≫
          t.hom.app (𝟙_ (QCoh X)) =
        (tensorPullback_unit f).inv ≫
          (tensorPullback f).map (structureSheafIsoTensorUnit X).hom at hstd
      have hunit : (Functor.Monoidal.εIso F).hom ≫
          F.map (structureSheafIsoTensorUnit X).inv ≫
          t.hom.app (structureSheaf X) = (tensorPullback_unit f).inv := by
        apply (cancel_mono ((tensorPullback f).map
          (structureSheafIsoTensorUnit X).hom)).1
        calc
          (Functor.Monoidal.εIso F).hom ≫
              F.map (structureSheafIsoTensorUnit X).inv ≫
              t.hom.app (structureSheaf X) ≫
              (tensorPullback f).map (structureSheafIsoTensorUnit X).hom =
              (Functor.Monoidal.εIso F).hom ≫
                t.hom.app (𝟙_ (QCoh X)) := by
            have hn := congrArg
              (fun q ↦ (Functor.Monoidal.εIso F).hom ≫ q ≫
                (tensorPullback f).map (structureSheafIsoTensorUnit X).hom)
              (t.hom.naturality (structureSheafIsoTensorUnit X).inv)
            simpa [Category.assoc] using hn
          _ = (tensorPullback_unit f).inv ≫
              (tensorPullback f).map (structureSheafIsoTensorUnit X).hom := hstd
      have hs : t.hom.app (structureSheaf X) ≫
          (tensorPullback_unit f).hom =
        F.map (structureSheafIsoTensorUnit X).hom ≫
          (Functor.Monoidal.εIso F).inv := by
        calc
          t.hom.app (structureSheaf X) ≫ (tensorPullback_unit f).hom =
              F.map (structureSheafIsoTensorUnit X).hom ≫
                (Functor.Monoidal.εIso F).inv ≫
                (Functor.Monoidal.εIso F).hom ≫
                F.map (structureSheafIsoTensorUnit X).inv ≫
                t.hom.app (structureSheaf X) ≫
                (tensorPullback_unit f).hom := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (F.map (structureSheafIsoTensorUnit X).hom)
              (F.map (structureSheafIsoTensorUnit X).inv)]
            rw [← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
          _ = F.map (structureSheafIsoTensorUnit X).hom ≫
              (Functor.Monoidal.εIso F).inv ≫
              ((Functor.Monoidal.εIso F).hom ≫
                F.map (structureSheafIsoTensorUnit X).inv ≫
                t.hom.app (structureSheaf X)) ≫
              (tensorPullback_unit f).hom := by simp [Category.assoc]
          _ = F.map (structureSheafIsoTensorUnit X).hom ≫
              (Functor.Monoidal.εIso F).inv ≫
              (tensorPullback_unit f).inv ≫
              (tensorPullback_unit f).hom := by rw [hunit]
          _ = F.map (structureSheafIsoTensorUnit X).hom ≫
              (Functor.Monoidal.εIso F).inv := by simp
      simpa using hs

/-- Convert tensor-pullback compatibility to the standard monoidal class. -/
theorem IsTensorPullbackIso.to_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X} (t : F ≅ tensorPullback f)
    (h : IsTensorPullbackIso F t) : NatTrans.IsMonoidal t.hom :=
  (IsTensorPullbackIso.iff_isMonoidal F t).mp h

/-- Recover tensor-pullback compatibility from a standard monoidal class. -/
theorem IsTensorPullbackIso.of_isMonoidal
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f : GroupoidsOver.slice U ⟶ X} (t : F ≅ tensorPullback f)
    (h : NatTrans.IsMonoidal t.hom) : IsTensorPullbackIso F t :=
  (IsTensorPullbackIso.iff_isMonoidal F t).mpr h

/-- Two tensor-compatible realizations of a monoidal functor are related by a
2-arrow inducing their given comparison. -/
theorem existsUnique_hom_of_rightExactTensor_spec
    {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    [Groupoids.Hom.Affine (diagonal.{u + 1, u, u + 1} X)]
    {U : Over S} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Monoidal]
    {f f' : GroupoidsOver.slice U ⟶ X}
    (t : F ≅ tensorPullback f) (t' : F ≅ tensorPullback f')
    (ht : IsTensorPullbackIso F t) (ht' : IsTensorPullbackIso F t') :
    ∃ α : f ⟶ f', t ≪≫ tensorPullbackIso α = t' :=
  by
    letI := IsTensorPullbackIso.to_isMonoidal F t ht
    letI := IsTensorPullbackIso.to_isMonoidal F t' ht'
    have hcomp : IsTensorNatIso (t.symm ≪≫ t') := by
      apply IsTensorNatIso.of_isMonoidal
      change NatTrans.IsMonoidal (t.inv ≫ t'.hom)
      infer_instance
    obtain ⟨α, hα⟩ := exists_twoArrow_of_tensorIso f f' (t.symm ≪≫ t') hcomp
    refine ⟨α, ?_⟩
    rw [← hα]
    simp

/-- A right exact symmetric tensor functor on quasi-coherent modules of a
Noetherian algebraic stack with affine diagonal, preserving all small direct sums,
is induced by an essentially unique absolute morphism from the affine test scheme. -/
theorem existsUnique_hom_of_rightExactTensor
    {X : GroupoidsOver (Spec (.of (ULift.{u} ℤ)))} [AlgebraicStack X]
    [AlgebraicStack.IsNoetherian X]
    [Groupoids.Hom.Affine (diagonal.{u + 1, u, u + 1} X)]
    {U : Over (Spec (.of (ULift.{u} ℤ)))} [IsAffine U.left]
    (F : QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤)) [F.Braided]
    [PreservesFiniteColimits F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] :
    ∃ (f : GroupoidsOver.slice U ⟶ X) (t : F ≅ tensorPullback f),
      IsTensorPullbackIso F t ∧
        ∀ (f' : GroupoidsOver.slice U ⟶ X) (t' : F ≅ tensorPullback f'),
          IsTensorPullbackIso F t' →
            ∃ α : f ⟶ f', t ≪≫ tensorPullbackIso α = t' :=
  sorry

end AlgebraicGeometry.GroupoidsOver.QCoh
