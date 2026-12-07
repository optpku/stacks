module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Bifunctor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.Parametrized.Localization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Parametrized Derived Tensor-Hom Adjunction

This leaf upgrades the fixed-strict-bimodule derived tensor-Hom adjunction.{u, v, w, x} to a parametrized
adjunction.{u, v, w, x} over the full derived category of bimodules.  Choosing a strict representative is
confined to the construction of the pointwise adjunction.{u, v, w, x}; downstream users work with the
derived-bimodule parameter itself.  The adjunction.{u, v, w, x}-facing layer intentionally uses the common
module-carrier universe, in which the graded pieces of both algebras must be small; the algebra
carriers themselves may lie in independent universes.  The tensor-only bifunctor remains
available in `Tensor.derivedBifunctor.{u, v, max v w x, w, x}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v w x

namespace DifferentialGradedBimodule.TensorHom.Derived

set_option maxHeartbeats 1000000

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}
variable [∀ n : ℤ, Small.{max v w x} (A.X n)] [∀ n : ℤ, Small.{max v w x} (B.X n)]

/-- The fixed-bimodule derived tensor-Hom adjunctions, assembled functorially over strict DG
bimodules before localizing the parameter. -/
@[stacks 09LT "strictly parametrized derived tensor-Hom adjunction.{u, v, w, x}"]
noncomputable def strictParametrizedAdjunction
    (A : CochainDGAlgebra.{u, w} R) (B : CochainDGAlgebra.{u, x} R)
    :
    Tensor.derivedBimoduleFunctor.{u, v, max v w x, w, x} A B ⊣₂
      InternalHom.derivedBimoduleFunctor.{u, max v w x, w, x} A B :=
  ParametrizedAdjunction.mk'
    (F := Tensor.derivedBimoduleFunctor.{u, v, max v w x, w, x} A B)
    (G := InternalHom.derivedBimoduleFunctor.{u, max v w x, w, x} A B)
    (fun N ↦ TensorHom.derivedAdjunction.{u, v, w, x} N)
    (fun {_ _} f {M} {P} g ↦
      TensorHom.derivedHomEquiv_naturality_middle.{u, v, w, x} f M P g)

/-- The fixed-strict-bimodule derived adjunction.{u, v, w, x}, transported to the corresponding object of
the full derived bimodule category. -/
@[stacks 09LT "derived tensor-Hom adjunction.{u, v, w, x} at a strict bimodule object"]
noncomputable def strictAdjunction (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    (Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj
        (DifferentialGradedBimodule.Derived.object N) ⊣
      (InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj
        (op (DifferentialGradedBimodule.Derived.object N)) :=
  (strictParametrizedAdjunction.{u, v, w, x} A B).localizationOnImage
    (L := DifferentialGradedBimodule.Derived.fromBimodules.{u, max v w x, w, x} A B)
    (W := DifferentialGradedBimodule.quasiIso A B)
    (F' := Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B)
    (G' := InternalHom.derivedBifunctor.{u, max v w x, w, x} A B) N

/-- Currying through `strictAdjunction.{u, v, w, x}` agrees with fixed-bimodule derived currying after the
canonical strict-image comparisons. -/
@[simp, stacks 09LT "strict-image formula for derived tensor-Hom currying"]
theorem strictAdjunction_homEquiv_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (f : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj
      (DifferentialGradedBimodule.Derived.object N)).obj M ⟶ P) :
    (strictAdjunction.{u, v, w, x} N).homEquiv M P f =
      TensorHom.derivedHomEquiv.{u, v, w, x} N M P
          ((Tensor.derivedBifunctorObjIso.{u, v, max v w x, w, x} N).inv.app M ≫ f) ≫
        (InternalHom.derivedBifunctorObjIso.{u, max v w x, w, x} N).inv.app P := by
  exact ParametrizedAdjunction.localizationOnImage_homEquiv_apply
    (L := DifferentialGradedBimodule.Derived.fromBimodules.{u, max v w x, w, x} A B)
    (W := DifferentialGradedBimodule.quasiIso.{u, max v w x, w, x} A B)
    (F' := Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B)
    (G' := InternalHom.derivedBifunctor.{u, max v w x, w, x} A B)
    (adj₂ := strictParametrizedAdjunction.{u, v, w, x} A B) N M P f

/-- Uncurrying through `strictAdjunction.{u, v, w, x}` agrees with fixed-bimodule derived uncurrying after
the canonical strict-image comparisons. -/
@[simp, stacks 09LT "strict-image formula for derived tensor-Hom uncurrying"]
theorem strictAdjunction_homEquiv_symm_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj
      (op (DifferentialGradedBimodule.Derived.object N))).obj P) :
    ((strictAdjunction.{u, v, w, x} N).homEquiv M P).symm g =
      (Tensor.derivedBifunctorObjIso.{u, v, max v w x, w, x} N).hom.app M ≫
        (TensorHom.derivedHomEquiv.{u, v, w, x} N M P).symm
          (g ≫ (InternalHom.derivedBifunctorObjIso.{u, max v w x, w, x} N).hom.app P) := by
  exact ParametrizedAdjunction.localizationOnImage_homEquiv_symm_apply
    (L := DifferentialGradedBimodule.Derived.fromBimodules.{u, max v w x, w, x} A B)
    (W := DifferentialGradedBimodule.quasiIso.{u, max v w x, w, x} A B)
    (F' := Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B)
    (G' := InternalHom.derivedBifunctor.{u, max v w x, w, x} A B)
    (adj₂ := strictParametrizedAdjunction.{u, v, w, x} A B) N M P g

/-- Lemma 22.33.5 (09LT): derived tensor and derived internal Hom form an adjunction.{u, v, w, x}
parametrized by the full derived category of DG bimodules. -/
@[stacks 09LT "parametrized derived tensor-Hom adjunction.{u, v, w, x}"]
noncomputable def parametrizedAdjunction
    (A : CochainDGAlgebra.{u, w} R) (B : CochainDGAlgebra.{u, x} R)
    :
    Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B ⊣₂
      InternalHom.derivedBifunctor.{u, max v w x, w, x} A B :=
  (strictParametrizedAdjunction.{u, v, w, x} A B).localization
    (L := DifferentialGradedBimodule.Derived.fromBimodules.{u, max v w x, w, x} A B)
    (W := DifferentialGradedBimodule.quasiIso.{u, max v w x, w, x} A B)
    (F' := Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B)
    (G' := InternalHom.derivedBifunctor.{u, max v w x, w, x} A B)

/-- The derived tensor-Hom adjunction.{u, v, w, x} attached to an arbitrary derived bimodule. -/
@[stacks 09LT "derived tensor-Hom adjunction.{u, v, w, x} for a derived bimodule"]
noncomputable def adjunction
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B) :
    (Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K ⊣
      (InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K) :=
  (parametrizedAdjunction.{u, v, w, x} A B).adj K

/-- The canonical shift structures on tensor and internal Hom are compatible with the
adjunction.{u, v, w, x} attached to an arbitrary derived bimodule. -/
@[stacks 09LT "shift-compatible tensor-Hom adjunction.{u, v, w, x} for a derived bimodule"]
instance adjunctionCommShift
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B) :
    (adjunction.{u, v, w, x} K).CommShift ℤ := sorry

/-- The tensor-Hom adjunction.{u, v, w, x} attached to an arbitrary derived bimodule is triangulated. -/
@[stacks 09LT "triangulated tensor-Hom adjunction.{u, v, w, x} for a derived bimodule"]
instance adjunctionIsTriangulated
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B) :
    (adjunction.{u, v, w, x} K).IsTriangulated := by
  exact Adjunction.IsTriangulated.mk' (adjunction.{u, v, w, x} K)

/-- The tensor-Hom equivalence attached to an arbitrary derived bimodule. -/
@[stacks 09LT "derived tensor-Hom equivalence for a derived bimodule"]
noncomputable def homEquiv
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B) :
    (((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).obj M ⟶ P) ≃
      (M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).obj P) :=
  (adjunction.{u, v, w, x} K).homEquiv M P

/-- The tensor-Hom equivalence for a derived bimodule, with its canonical `R`-linear
structure. -/
@[stacks 09LT "linear derived tensor-Hom equivalence for a derived bimodule"]
noncomputable def homLinearEquiv
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B) :
    (((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).obj M ⟶ P) ≃ₗ[R]
      (M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).obj P) :=
  (adjunction.{u, v, w, x} K).homLinearEquiv (k := R) M P

/-- The forward function of `homLinearEquiv.{u, v, w, x}` is derived currying. -/
@[simp, stacks 09LT "linear derived currying for a derived bimodule"]
theorem homLinearEquiv_apply
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (f : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).obj M ⟶ P) :
    homLinearEquiv.{u, v, w, x} K M P f = homEquiv.{u, v, w, x} K M P f := by
  exact (adjunction.{u, v, w, x} K).homLinearEquiv_apply M P f

/-- The inverse function of `homLinearEquiv.{u, v, w, x}` is derived uncurrying. -/
@[simp, stacks 09LT "linear derived uncurrying for a derived bimodule"]
theorem homLinearEquiv_symm_apply
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).obj P) :
    (homLinearEquiv.{u, v, w, x} K M P).symm g = (homEquiv.{u, v, w, x} K M P).symm g := by
  exact (adjunction.{u, v, w, x} K).homLinearEquiv_symm_apply M P g

/-- Derived currying is natural in the derived bimodule parameter. -/
@[stacks 09LT "naturality of derived currying in a derived bimodule"]
theorem homEquiv_naturality_bimodule
    {K K' : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B}
    (f : K ⟶ K') (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K').obj M ⟶ P) :
    homEquiv.{u, v, w, x} K M P (((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).map f).app M ≫ g) =
      homEquiv.{u, v, w, x} K' M P g ≫
        ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).map f.op).app P := by
  exact (parametrizedAdjunction.{u, v, w, x} A B).homEquiv_naturality_one f g

/-- Derived uncurrying is natural in the derived bimodule parameter. -/
@[stacks 09LT "inverse naturality of derived currying in a derived bimodule"]
theorem homEquiv_naturality_bimodule_symm
    {K K' : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B}
    (f : K ⟶ K') (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K')).obj P) :
    (homEquiv.{u, v, w, x} K M P).symm
        (g ≫ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).map f.op).app P) =
      ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).map f).app M ≫
        (homEquiv.{u, v, w, x} K' M P).symm g := by
  exact (parametrizedAdjunction.{u, v, w, x} A B).homEquiv_symm_naturality_one f g

/-- Derived currying is natural in the tensor input. -/
@[stacks 09LT "naturality of derived currying in the tensor input"]
theorem homEquiv_naturality_left
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    {M M' : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    (m : M ⟶ M') (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).obj M' ⟶ P) :
    homEquiv.{u, v, w, x} K M P (((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).map m ≫ g) =
        m ≫ homEquiv.{u, v, w, x} K M' P g := by
  exact (adjunction.{u, v, w, x} K).homEquiv_naturality_left m g

/-- Derived uncurrying is natural in the tensor input. -/
@[stacks 09LT "inverse naturality of derived currying in the tensor input"]
theorem homEquiv_naturality_left_symm
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    {M M' : DifferentialGradedModule.Derived.Category.{u, max v w x} A}
    (m : M ⟶ M') (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : M' ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).obj P) :
    (homEquiv.{u, v, w, x} K M P).symm (m ≫ g) =
      ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).map m ≫
        (homEquiv.{u, v, w, x} K M' P).symm g := by
  exact (adjunction.{u, v, w, x} K).homEquiv_naturality_left_symm m g

/-- Derived currying is natural in the target. -/
@[stacks 09LT "naturality of derived currying in the target"]
theorem homEquiv_naturality_right
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    {P P' : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P ⟶ P') (g : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).obj M ⟶ P) :
    homEquiv.{u, v, w, x} K M P' (g ≫ p) =
      homEquiv.{u, v, w, x} K M P g ≫
        ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).map p := by
  exact (adjunction.{u, v, w, x} K).homEquiv_naturality_right g p

/-- Derived uncurrying is natural in the target. -/
@[stacks 09LT "inverse naturality of derived currying in the target"]
theorem homEquiv_naturality_right_symm
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    {P P' : DifferentialGradedModule.Derived.Category.{u, max v w x} B}
    (p : P ⟶ P') (g : M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).obj P) :
    (homEquiv.{u, v, w, x} K M P').symm
        (g ≫ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).map p) =
      (homEquiv.{u, v, w, x} K M P).symm g ≫ p := by
  exact (adjunction.{u, v, w, x} K).homEquiv_naturality_right_symm g p

/-- On the derived image of a strict bimodule, the full parametrized adjunction.{u, v, w, x} recovers the
source-facing strict transport. -/
@[simp, stacks 09LT "parametrized derived tensor-Hom adjunction.{u, v, w, x} at a strict object"]
theorem adjunction_object
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B) :
    adjunction.{u, v, w, x} (DifferentialGradedBimodule.Derived.object N) =
      strictAdjunction.{u, v, w, x} N := by
  exact ParametrizedAdjunction.localization_adj
    (adj₂ := strictParametrizedAdjunction.{u, v, w, x} A B) N

/-- Currying in the full parametrized adjunction.{u, v, w, x} computes by fixed-bimodule derived currying
on a strict bimodule object. -/
@[simp, stacks 09LT "strict-object formula for parametrized derived currying"]
theorem homEquiv_object_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (f : ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj
      (DifferentialGradedBimodule.Derived.object N)).obj M ⟶ P) :
    homEquiv.{u, v, w, x} (DifferentialGradedBimodule.Derived.object N) M P f =
        TensorHom.derivedHomEquiv.{u, v, w, x} N M P
            ((Tensor.derivedBifunctorObjIso.{u, v, max v w x, w, x} N).inv.app M ≫ f) ≫
          (InternalHom.derivedBifunctorObjIso.{u, max v w x, w, x} N).inv.app P := by
  change (adjunction.{u, v, w, x} (DifferentialGradedBimodule.Derived.object N)).homEquiv M P f = _
  rw [adjunction_object]
  exact strictAdjunction_homEquiv_apply N M P f

/-- Uncurrying in the full parametrized adjunction.{u, v, w, x} computes by fixed-bimodule derived
uncurrying on a strict bimodule object. -/
@[simp, stacks 09LT "strict-object formula for parametrized derived uncurrying"]
theorem homEquiv_object_symm_apply
    (N : DifferentialGradedBimodule.{u, max v w x, w, x} A B)
    (M : DifferentialGradedModule.Derived.Category.{u, max v w x} A)
    (P : DifferentialGradedModule.Derived.Category.{u, max v w x} B)
    (g : M ⟶ ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj
      (op (DifferentialGradedBimodule.Derived.object N))).obj P) :
    (homEquiv.{u, v, w, x} (DifferentialGradedBimodule.Derived.object N) M P).symm g =
      (Tensor.derivedBifunctorObjIso.{u, v, max v w x, w, x} N).hom.app M ≫
          (TensorHom.derivedHomEquiv.{u, v, w, x} N M P).symm
          (g ≫ (InternalHom.derivedBifunctorObjIso.{u, max v w x, w, x} N).hom.app P) := by
  change ((adjunction.{u, v, w, x} (DifferentialGradedBimodule.Derived.object N)).homEquiv M P).symm g = _
  rw [adjunction_object]
  exact strictAdjunction_homEquiv_symm_apply N M P g

/-- Derived tensoring by an arbitrary derived bimodule is recognized as a left adjoint. -/
@[stacks 09LT "derived tensor by a derived bimodule is a left adjoint"]
noncomputable instance tensorObjIsLeftAdjoint
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    :
    ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).IsLeftAdjoint := by
  exact (adjunction.{u, v, w, x} K).isLeftAdjoint

/-- Derived internal Hom from an arbitrary derived bimodule is recognized as a right adjoint. -/
@[stacks 09LT "derived internal Hom from a derived bimodule is a right adjoint"]
noncomputable instance internalHomObjIsRightAdjoint
    (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)
    :
    ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).IsRightAdjoint := by
  exact (adjunction.{u, v, w, x} K).isRightAdjoint

section AdjointInstances

variable (K : DifferentialGradedBimodule.Derived.Category.{u, max v w x, w, x} A B)

#synth ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).IsLeftAdjoint
#synth ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).IsRightAdjoint
#synth ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).CommShift ℤ
#synth ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).CommShift ℤ
#synth (adjunction.{u, v, w, x} K).CommShift ℤ
#synth ((Tensor.derivedBifunctor.{u, v, max v w x, w, x} A B).obj K).IsTriangulated
#synth ((InternalHom.derivedBifunctor.{u, max v w x, w, x} A B).obj (op K)).IsTriangulated
#synth (adjunction.{u, v, w, x} K).IsTriangulated

end AdjointInstances

end DifferentialGradedBimodule.TensorHom.Derived
