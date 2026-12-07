module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed.ExplicitOwner
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparisons for fixed-right derived tensor and internal Hom

Ambient braided closed comparisons are transported through the tensor model.
@stack 0BYN
@stack 0A65
@stack 0A67
@stack 0A8J
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
noncomputable section
universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ K L : CochainComplex C ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]
variable [MonoidalCategory (DerivedCategory C)]

variable [BraidedCategory (DerivedCategory C)]

/-- Stacks 0A8J: source-order composition of derived internal-Hom objects with an explicit ambient
fixed-right model.  The model comparison transports the canonical derived tensor source to the
ambient tensor before applying generic braided closed composition. -/
@[stacks 0A8J "derived internal-Hom composition from an explicit tensor model"]
noncomputable def compOf
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.obj
        ((MonoidalClosed.ihomOf H L).obj N)
        ((MonoidalClosed.ihomOf H K).obj L) ⟶
      (MonoidalClosed.ihomOf H K).obj N :=
  (DerivedTensor.Right.Monoidal.Model.objIsoTensor M
      ((MonoidalClosed.ihomOf H L).obj N)
      ((MonoidalClosed.ihomOf H K).obj L)).hom ≫
    MonoidalClosed.Source.compOf H K L N

/-- Stacks 0A8J: specification of the explicit derived internal-Hom composition. -/
@[stacks 0A8J "derived internal-Hom composition specification"]
theorem compOf_spec
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    compOf H M K L N =
      (DerivedTensor.Right.Monoidal.Model.objIsoTensor M
        ((MonoidalClosed.ihomOf H L).obj N)
        ((MonoidalClosed.ihomOf H K).obj L)).hom ≫
        MonoidalClosed.Source.compOf H K L N := rfl

namespace TensorInternalHom

/-- Stacks 0BYN: the tensor/internal-Hom comparison for canonical fixed-right derived tensoring.
The explicit model transports the generic braided closed comparison between `⊗ᴸ` and the
ambient tensor, so no proof-local monoidal or closed instance is hidden in the construction. -/
@[stacks 0BYN "derived tensor/internal-Hom comparison from explicit owners"]
noncomputable def comparisonOf
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L E : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.obj K ((MonoidalClosed.ihomOf H E).obj L) ⟶
      (MonoidalClosed.ihomOf H E).obj (DerivedTensor.Right.obj K L) :=
  (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K
      ((MonoidalClosed.ihomOf H E).obj L)).hom ≫
    MonoidalClosed.TensorInternalHom.comparisonOf H K L E ≫
    (MonoidalClosed.ihomOf H E).map
      (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K L).inv

/-- The canonical derived tensor/internal-Hom comparison is the ambient comparison transported
along the two objectwise tensor-model isomorphisms. -/
@[stacks 0BYN "derived tensor/internal-Hom comparison specification"]
theorem comparisonOf_spec
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L E : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    comparisonOf H T K L E =
      (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K
        ((MonoidalClosed.ihomOf H E).obj L)).hom ≫
        MonoidalClosed.TensorInternalHom.comparisonOf H K L E ≫
        (MonoidalClosed.ihomOf H E).map
          (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K L).inv := rfl

/-- The canonical derived tensor/internal-Hom comparison is natural in its tensor factor. -/
@[stacks 0BYN "derived tensor/internal-Hom tensor naturality"]
theorem comparisonOf_natural_tensor
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    {K₁ K₂ L E : DerivedCategory C} (fK : K₁ ⟶ K₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((DerivedTensor.Right.functor ((MonoidalClosed.ihomOf H E).obj L)).map fK)
      (comparisonOf H T K₁ L E)
      (comparisonOf H T K₂ L E)
      ((MonoidalClosed.ihomOf H E).map ((DerivedTensor.Right.functor L).map fK)) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [T.objIsoTensor_naturality_assoc ((H.ihomOf E).obj L) fK]
  rw [cancel_epi]
  rw [(MonoidalClosed.TensorInternalHom.comparisonOf_natural_tensor H fK).w_assoc]
  simp only [← Functor.map_comp]
  rw [T.objIsoTensor_inv_naturality L fK]

end TensorInternalHom

/-- The explicit derived internal-Hom composition is covariantly natural in its target. -/
@[stacks 0A8J "derived internal-Hom composition target naturality"]
theorem compOf_natural_target
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L : DerivedCategory C) [DerivedTensor.Right.Has (C := C)]
    {N₁ N₂ : DerivedCategory C} (f : N₁ ⟶ N₂) :
    CommSq
      ((DerivedTensor.Right.functor ((MonoidalClosed.ihomOf H K).obj L)).map
        ((MonoidalClosed.ihomOf H L).map f))
      (compOf H M K L N₁)
      (compOf H M K L N₂)
      ((MonoidalClosed.ihomOf H K).map f) := by
  refine ⟨?_⟩
  dsimp only [compOf]
  simp only [Category.assoc]
  rw [M.objIsoTensor_naturality_assoc ((H.ihomOf K).obj L)
    ((H.ihomOf L).map f)]
  rw [cancel_epi]
  conv_rhs => rw [← Category.assoc]
  exact (MonoidalClosed.Source.compOf_natural_target H K L f).w

/-- Equality form of target naturality for explicit derived internal-Hom composition. -/
@[reassoc, stacks 0A8J "derived internal-Hom composition target naturality equation"]
theorem compOf_natural_target_assoc
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L : DerivedCategory C) [DerivedTensor.Right.Has (C := C)]
    {N₁ N₂ : DerivedCategory C} (f : N₁ ⟶ N₂) :
    (DerivedTensor.Right.functor ((MonoidalClosed.ihomOf H K).obj L)).map
          ((MonoidalClosed.ihomOf H L).map f) ≫
        compOf H M K L N₂ =
      compOf H M K L N₁ ≫ (MonoidalClosed.ihomOf H K).map f :=
  (compOf_natural_target H M K L f).w

namespace InternalHomTensor

/-- 0A65: the iterated derived internal-Hom isomorphism selected by an explicit closed owner and
fixed-right tensor model.  The ambient tensor-source isomorphism is transported to the canonical
derived tensor through `objIsoTensor`. -/
@[stacks 0A65, stacks 01CN, stacks 03EO, stacks 08DJ "derived internal-Hom tensor-source isomorphism"]
noncomputable def isoOf
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L M : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    (MonoidalClosed.ihomOf H K).obj ((MonoidalClosed.ihomOf H L).obj M) ≅
      (MonoidalClosed.ihomOf H (DerivedTensor.Right.obj K L)).obj M :=
  MonoidalClosed.InternalHomTensor.isoOf H K L M ≪≫
    MonoidalClosed.internalHomMapIsoOf H
      (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K L) (Iso.refl M)

/-- The derived iterated internal-Hom isomorphism is specified by ambient transport along the
chosen tensor model. -/
@[stacks 01CN "derived internal-Hom tensor-source isomorphism specification"]
theorem isoOf_spec
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L M : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    isoOf H T K L M =
      MonoidalClosed.InternalHomTensor.isoOf H K L M ≪≫
        MonoidalClosed.internalHomMapIsoOf H
          (DerivedTensor.Right.Monoidal.Model.objIsoTensor T K L) (Iso.refl M) := rfl

/-- The derived iterated internal-Hom isomorphism is contravariantly natural in its left factor. -/
@[stacks 03EO "derived internal-Hom tensor-source left naturality"]
theorem isoOf_natural_left
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    {K₁ K₂ L M : DerivedCategory C} (f : K₁ ⟶ K₂)
    [DerivedTensor.Right.Has (C := C)] :
    (MonoidalClosed.preOf H f).app ((MonoidalClosed.ihomOf H L).obj M) ≫
          (isoOf H T K₁ L M).hom =
      (isoOf H T K₂ L M).hom ≫
        (MonoidalClosed.preOf H ((DerivedTensor.Right.functor L).map f)).app M := by
  dsimp only [isoOf]
  simp only [Iso.trans_hom, MonoidalClosed.internalHomMapIsoOf_hom,
    Iso.refl_hom, MonoidalClosed.internalHomMapOf_pre, Category.assoc]
  rw [← Category.assoc, MonoidalClosed.InternalHomTensor.isoOf_natural_left H f,
    Category.assoc]
  rw [cancel_epi]
  rw [← MonoidalClosed.preOf_comp_app H (f ▷ L) (T.objIsoTensor K₁ L).hom M]
  rw [← MonoidalClosed.preOf_comp_app H (T.objIsoTensor K₂ L).hom
    ((DerivedTensor.Right.functor L).map f) M]
  rw [← MonoidalCategory.tensorHom_id]
  rw [T.objIsoTensor_naturality L f]

/-- The derived iterated internal-Hom isomorphism is contravariantly natural in its middle factor. -/
@[stacks 03EO "derived internal-Hom tensor-source middle naturality"]
theorem isoOf_natural_middle
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K : DerivedCategory C) {L₁ L₂ M : DerivedCategory C} (f : L₁ ⟶ L₂)
    [DerivedTensor.Right.Has (C := C)] :
    (MonoidalClosed.ihomOf H K).map ((MonoidalClosed.preOf H f).app M) ≫
          (isoOf H T K L₁ M).hom =
      (isoOf H T K L₂ M).hom ≫
        (MonoidalClosed.preOf H ((tensorMapOf H T f).app K)).app M := by
  dsimp only [isoOf]
  simp only [Iso.trans_hom, MonoidalClosed.internalHomMapIsoOf_hom,
    Iso.refl_hom, MonoidalClosed.internalHomMapOf_pre, Category.assoc]
  rw [← Category.assoc, MonoidalClosed.InternalHomTensor.isoOf_natural_middle H K f,
    Category.assoc]
  rw [cancel_epi]
  rw [← MonoidalClosed.preOf_comp_app H (K ◁ f) (T.objIsoTensor K L₁).hom M]
  rw [← MonoidalClosed.preOf_comp_app H (T.objIsoTensor K L₂).hom
    ((tensorMapOf H T f).app K) M]
  rw [← MonoidalCategory.id_tensorHom]
  rw [tensorMapOf_objIsoTensor H T f K]

/-- The derived iterated internal-Hom isomorphism is covariantly natural in its target. -/
@[stacks 03EO "derived internal-Hom tensor-source target naturality"]
theorem isoOf_natural_right
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L : DerivedCategory C) {M₁ M₂ : DerivedCategory C} (f : M₁ ⟶ M₂)
    [DerivedTensor.Right.Has (C := C)] :
    (MonoidalClosed.ihomOf H K).map ((MonoidalClosed.ihomOf H L).map f) ≫
          (isoOf H T K L M₂).hom =
      (isoOf H T K L M₁).hom ≫
        (MonoidalClosed.ihomOf H (DerivedTensor.Right.obj K L)).map f := by
  dsimp only [isoOf]
  simp only [Iso.trans_hom, MonoidalClosed.internalHomMapIsoOf_hom,
    Iso.refl_hom, MonoidalClosed.internalHomMapOf_pre, Category.assoc]
  rw [← Category.assoc, MonoidalClosed.InternalHomTensor.isoOf_natural_right H K L f,
    Category.assoc]
  rw [cancel_epi]
  exact (MonoidalClosed.preOf_naturality H (T.objIsoTensor K L).hom f).symm

end InternalHomTensor

namespace TensorRight

/-- Stacks 0A67, 0A8U, and 0A92: the source-order tensor-to-iterated internal-Hom comparison
selected by an explicit closed owner and a fixed-right tensor model.  Here `K` is the fixed right
parameter of the canonical derived tensor functor. -/
@[stacks 0A67, stacks 0A8U, stacks 0A92 "derived tensor-to-iterated internal-Hom comparison"]
noncomputable def comparisonOf
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L M : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.obj ((MonoidalClosed.ihomOf H L).obj M) K ⟶
      (MonoidalClosed.ihomOf H ((MonoidalClosed.ihomOf H K).obj L)).obj M :=
  (DerivedTensor.Right.Monoidal.Model.objIsoTensor T
      ((MonoidalClosed.ihomOf H L).obj M) K).hom ≫
    MonoidalClosed.TensorRight.comparisonOf H K L M

/-- The derived tensor-to-iterated comparison is specified by its ambient model transport. -/
@[stacks 0A8U "derived tensor-to-iterated comparison specification"]
theorem comparisonOf_spec
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L M : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    comparisonOf H T K L M =
      (DerivedTensor.Right.Monoidal.Model.objIsoTensor T
          ((MonoidalClosed.ihomOf H L).obj M) K).hom ≫
        MonoidalClosed.TensorRight.comparisonOf H K L M := rfl

/-- The derived tensor-to-iterated comparison is natural in the fixed tensor factor. -/
@[stacks 0A8U "derived tensor-to-iterated tensor naturality"]
theorem comparisonOf_natural_tensor
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    {K₁ K₂ L M : DerivedCategory C} (fK : K₁ ⟶ K₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((tensorMapOf H T fK).app ((MonoidalClosed.ihomOf H L).obj M))
      (comparisonOf H T K₁ L M)
      (comparisonOf H T K₂ L M)
      ((MonoidalClosed.preOf H ((MonoidalClosed.preOf H fK).app L)).app M) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [tensorMapOf_objIsoTensor_assoc H T fK ((H.ihomOf L).obj M)]
  rw [cancel_epi]
  exact (MonoidalClosed.TensorRight.comparisonOf_natural_tensor H fK).w

/-- The derived tensor-to-iterated comparison is contravariantly natural in its middle factor. -/
@[stacks 0A8U "derived tensor-to-iterated middle naturality"]
theorem comparisonOf_natural_middle
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K : DerivedCategory C) {L₁ L₂ M : DerivedCategory C} (fL : L₁ ⟶ L₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((DerivedTensor.Right.functor K).map ((MonoidalClosed.preOf H fL).app M))
      (comparisonOf H T K L₂ M)
      (comparisonOf H T K L₁ M)
      ((MonoidalClosed.preOf H ((MonoidalClosed.ihomOf H K).map fL)).app M) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [T.objIsoTensor_naturality_assoc K ((H.preOf fL).app M)]
  rw [cancel_epi]
  exact (MonoidalClosed.TensorRight.comparisonOf_natural_middle H K fL).w

/-- The derived tensor-to-iterated comparison is covariantly natural in its target. -/
@[stacks 0A8U "derived tensor-to-iterated target naturality"]
theorem comparisonOf_natural_target
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L : DerivedCategory C) {M₁ M₂ : DerivedCategory C} (fM : M₁ ⟶ M₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((DerivedTensor.Right.functor K).map ((MonoidalClosed.ihomOf H L).map fM))
      (comparisonOf H T K L M₁)
      (comparisonOf H T K L M₂)
      ((MonoidalClosed.ihomOf H ((MonoidalClosed.ihomOf H K).obj L)).map fM) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [T.objIsoTensor_naturality_assoc K ((H.ihomOf L).map fM)]
  rw [cancel_epi]
  exact (MonoidalClosed.TensorRight.comparisonOf_natural_target H K L fM).w

end TensorRight

namespace TensorInternalHom

/-- The canonical derived tensor/internal-Hom comparison is natural in the internal-Hom target. -/
@[stacks 0BYN "derived tensor/internal-Hom target naturality"]
theorem comparisonOf_natural_target
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K E : DerivedCategory C) {L₁ L₂ : DerivedCategory C} (fL : L₁ ⟶ L₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((tensorMapOf H T ((MonoidalClosed.ihomOf H E).map fL)).app K)
      (comparisonOf H T K L₁ E)
      (comparisonOf H T K L₂ E)
      ((MonoidalClosed.ihomOf H E).map ((tensorMapOf H T fL).app K)) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [tensorMapOf_objIsoTensor_assoc H T ((H.ihomOf E).map fL) K]
  rw [cancel_epi]
  rw [(MonoidalClosed.TensorInternalHom.comparisonOf_natural_target H K E fL).w_assoc]
  simp only [← Functor.map_comp]
  rw [tensorMapOf_objIsoTensor_inv H T fL K]

/-- The canonical derived tensor/internal-Hom comparison is contravariantly natural in its
internal-Hom source. -/
@[stacks 0BYN "derived tensor/internal-Hom source naturality"]
theorem comparisonOf_natural_source
    (H : MonoidalClosed (DerivedCategory C))
    (T : DerivedTensor.Right.Monoidal.Model (C := C))
    (K L : DerivedCategory C) {E₁ E₂ : DerivedCategory C} (fE : E₁ ⟶ E₂)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((tensorMapOf H T ((MonoidalClosed.preOf H fE).app L)).app K)
      (comparisonOf H T K L E₂)
      (comparisonOf H T K L E₁)
      ((MonoidalClosed.preOf H fE).app (DerivedTensor.Right.obj K L)) := by
  refine ⟨?_⟩
  dsimp only [comparisonOf]
  simp only [Category.assoc]
  rw [tensorMapOf_objIsoTensor_assoc H T ((H.preOf fE).app L) K]
  rw [cancel_epi]
  rw [(MonoidalClosed.TensorInternalHom.comparisonOf_natural_source H K L fE).w_assoc]
  rw [MonoidalClosed.preOf_naturality H fE (T.objIsoTensor K L).inv]

end TensorInternalHom

/-- The explicit derived internal-Hom composition is contravariantly natural in its source. -/
@[stacks 0A8J "derived internal-Hom composition source naturality"]
theorem compOf_natural_source
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    {K₁ K₂ : DerivedCategory C} (f : K₁ ⟶ K₂) (L N : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((tensorMapOf H M ((MonoidalClosed.preOf H f).app L)).app
        ((MonoidalClosed.ihomOf H L).obj N))
      (compOf H M K₂ L N)
      (compOf H M K₁ L N)
      ((MonoidalClosed.preOf H f).app N) := by
  refine ⟨?_⟩
  dsimp only [compOf]
  simp only [Category.assoc]
  rw [tensorMapOf_objIsoTensor_assoc H M ((H.preOf f).app L) ((H.ihomOf L).obj N)]
  rw [cancel_epi]
  conv_rhs => rw [← Category.assoc]
  exact (MonoidalClosed.Source.compOf_natural_source H f).w

/-- Equality form of source naturality for explicit derived internal-Hom composition. -/
@[reassoc, stacks 0A8J "derived internal-Hom composition source naturality equation"]
theorem compOf_natural_source_assoc
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    {K₁ K₂ : DerivedCategory C} (f : K₁ ⟶ K₂) (L N : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    (tensorMapOf H M ((MonoidalClosed.preOf H f).app L)).app
          ((MonoidalClosed.ihomOf H L).obj N) ≫
        compOf H M K₁ L N =
      compOf H M K₂ L N ≫ (MonoidalClosed.preOf H f).app N :=
  (compOf_natural_source H M f L N).w

/-- The middle variable has opposite variance on the two factors of explicit derived
internal-Hom composition. -/
@[stacks 0A8J "derived internal-Hom composition middle naturality"]
theorem compOf_natural_middle
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K : DerivedCategory C) {L₁ L₂ : DerivedCategory C} (g : L₁ ⟶ L₂)
    (N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    CommSq
      ((DerivedTensor.Right.functor ((MonoidalClosed.ihomOf H K).obj L₁)).map
        ((MonoidalClosed.preOf H g).app N))
      ((tensorMapOf H M ((MonoidalClosed.ihomOf H K).map g)).app
        ((MonoidalClosed.ihomOf H L₂).obj N))
      (compOf H M K L₁ N)
      (compOf H M K L₂ N) := by
  refine ⟨?_⟩
  dsimp only [compOf]
  rw [M.objIsoTensor_naturality_assoc ((H.ihomOf K).obj L₁) ((H.preOf g).app N)]
  rw [tensorMapOf_objIsoTensor_assoc H M ((H.ihomOf K).map g) ((H.ihomOf L₂).obj N)]
  rw [cancel_epi]
  exact MonoidalClosed.Source.compOf_natural_middle H K g

/-- Equality form of middle-variable naturality for explicit derived internal-Hom composition. -/
@[reassoc, stacks 0A8J "derived internal-Hom composition middle naturality equation"]
theorem compOf_natural_middle_assoc
    (H : MonoidalClosed (DerivedCategory C))
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (K : DerivedCategory C) {L₁ L₂ : DerivedCategory C} (g : L₁ ⟶ L₂)
    (N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    (DerivedTensor.Right.functor ((MonoidalClosed.ihomOf H K).obj L₁)).map
          ((MonoidalClosed.preOf H g).app N) ≫
        compOf H M K L₁ N =
      (tensorMapOf H M ((MonoidalClosed.ihomOf H K).map g)).app
          ((MonoidalClosed.ihomOf H L₂).obj N) ≫
        compOf H M K L₂ N :=
  (compOf_natural_middle H M K g N).w


end CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed
