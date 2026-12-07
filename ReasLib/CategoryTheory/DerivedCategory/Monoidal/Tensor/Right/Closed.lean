module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed.Parametrized
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed.ExplicitOwner
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed.Comparisons
import Mathlib.Tactic.CrossRefAttribute

/-! # Ambient closed adjunctions for fixed-right derived tensoring
The default API and `Strong` facade specialize the explicit owners exported by the submodules.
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

variable [MonoidalClosed (DerivedCategory C)]

namespace Generated

/-- Stacks 064M: the generated coherent fixed-right derived tensor bifunctor from the ambient
monoidal-closed instance.  It is the mate-generated owner from the pointwise adjunctions, not an
automatic identification with an independently chosen `DerivedTensor.Bifunctor`; a comparison
statement must be supplied separately. -/
@[stacks 064M "generated fixed-right derived tensor"]
noncomputable abbrev functor
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] :
    DerivedCategory C ⥤ DerivedCategory C ⥤ DerivedCategory C :=
  functorOf (inferInstance : MonoidalClosed (DerivedCategory C)) M

/-- Stacks 064M: the generated coherent parametrized adjunction for ambient fixed-right derived
tensoring. -/
@[stacks 064M "generated fixed-right derived adjunction"]
noncomputable abbrev adj₂
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] :
    functor M ⊣₂ MonoidalClosed.internalHom :=
  adj₂Of (inferInstance : MonoidalClosed (DerivedCategory C)) M

end Generated

/-- Stacks 064M: the ambient fixed-right tensor adjunction supplied by the braided closed
derived category.  This entry only uses the ambient monoidal-closed structure; it does not claim
that the tensor functor is a derived functor of the homotopy-level source. -/
@[stacks 064M "ambient fixed-right tensor adjunction"]
noncomputable def ambientAdjunction (E : DerivedCategory C) :
    MonoidalCategory.tensorRight E ⊣ (ihom E) :=
  ambientAdjunctionOf (inferInstance : MonoidalClosed (DerivedCategory C)) E

/-- Stacks 064M: the source-facing Hom equivalence for ambient fixed-right tensoring. -/
@[stacks 064M "ambient fixed-right tensor Hom equivalence"]
noncomputable abbrev ambientHomEquiv (E K N : DerivedCategory C) :
    ((MonoidalCategory.tensorRight E).obj K ⟶ N) ≃ (K ⟶ (ihom E).obj N) :=
  (ambientAdjunction E).homEquiv K N

/-- Stacks 064M: the source-facing inverse Hom equivalence for ambient fixed-right tensoring. -/
@[stacks 064M "ambient fixed-right tensor uncurrying equivalence"]
noncomputable abbrev ambientUncurryEquiv (E K N : DerivedCategory C) :
    (K ⟶ (ihom E).obj N) ≃ ((MonoidalCategory.tensorRight E).obj K ⟶ N) :=
  (ambientHomEquiv E K N).symm

/-- Stacks 064M: transport the ambient closed adjunction to the canonical fixed-right derived
tensor functor using an explicit ambient model. -/
@[stacks 064M, stacks 0A63 "fixed-right derived tensor adjunction"]
noncomputable def adjunction (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ⊣ (ihom E) :=
  adjunctionOf (inferInstance : MonoidalClosed (DerivedCategory C)) M E

/-- Stacks 064M: the source-facing Hom equivalence for an explicit fixed-right derived model. -/
@[stacks 064M, stacks 0A63 "fixed-right derived tensor Hom equivalence"]
noncomputable abbrev homEquiv (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E K N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
  ((DerivedTensor.Right.functor E).obj K ⟶ N) ≃ (K ⟶ (ihom E).obj N) :=
  (adjunction M E).homEquiv K N

/-- Stacks 064M: the source-facing inverse Hom equivalence for an explicit fixed-right derived
model. -/
@[stacks 064M, stacks 0A63 "fixed-right derived tensor uncurrying equivalence"]
noncomputable abbrev uncurryEquiv (M : DerivedTensor.Right.Monoidal.Model (C := C))
    (E K N : DerivedCategory C) [DerivedTensor.Right.Has (C := C)] :
  (K ⟶ (ihom E).obj N) ≃ ((DerivedTensor.Right.functor E).obj K ⟶ N) :=
  (homEquiv M E K N).symm

namespace Generated

/-- Stacks 064M: the ambient generated bifunctor specializes to fixed-right derived tensoring. -/
@[simp, stacks 064M "generated fixed-right tensor specialization"]
theorem functor_obj
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] (E : DerivedCategory C) :
    (functor M).obj E = DerivedTensor.Right.functor E := rfl

/-- Stacks 064M: the ambient generated bifunctor uses the canonical mate in its right factor. -/
@[simp, stacks 064M "generated fixed-right tensor map"]
theorem functor_map
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] {E₁ E₂ : DerivedCategory C}
    (f : E₁ ⟶ E₂) :
    (functor M).map f = MonoidalClosed.leftAdjointMap (fun E => adjunction M E) f := rfl

/-- Stacks 064M: the component of the ambient generated parametrized adjunction is its
fixed-right derived adjunction. -/
@[simp, stacks 064M "generated fixed-right adjunction component"]
theorem adj₂_adj
    (M : DerivedTensor.Right.Monoidal.Model (C := C))
    [DerivedTensor.Right.Has (C := C)] (E : DerivedCategory C) :
    (adj₂ M).adj E = adjunction M E := rfl

end Generated

namespace Counit

/-- Stacks 064M: transport the ambient closed adjunction to the fixed-right derived tensor
functor from explicit counit and universal-property data. -/
@[stacks 064M "explicit fixed-right derived tensor adjunction"]
noncomputable def adjunction (E : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ⊣ (ihom E) :=
  adjunctionOf (inferInstance : MonoidalClosed (DerivedCategory C)) E ε h

/-- Stacks 064M: the source-facing Hom equivalence from explicit ambient comparison data. -/
@[stacks 064M "explicit fixed-right derived tensor Hom equivalence"]
noncomputable abbrev homEquiv (E K N : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
  ((DerivedTensor.Right.functor E).obj K ⟶ N) ≃ (K ⟶ (ihom E).obj N) :=
  (adjunction E ε h).homEquiv K N

/-- Stacks 064M: the source-facing inverse Hom equivalence from explicit ambient comparison
data. -/
@[stacks 064M "explicit fixed-right derived tensor uncurrying equivalence"]
noncomputable abbrev uncurryEquiv (E K N : DerivedCategory C)
    (ε : DerivedCategory.Qh (C := C) ⋙ MonoidalCategory.tensorRight E ⟶
      DerivedTensor.Right.sourceFunctor E)
    (h : (MonoidalCategory.tensorRight E).IsLeftDerivedFunctor ε
      (DerivedTensor.Right.qis (C := C)))
    [DerivedTensor.Right.Has (C := C)] :
  (K ⟶ (ihom E).obj N) ≃ ((DerivedTensor.Right.functor E).obj K ⟶ N) :=
  (homEquiv E K N ε h).symm

end Counit

namespace Strong

variable [SymmetricCategory C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [(DerivedCategory.Qh (C := C)).Monoidal]

/-- Stacks 064M: the fixed-right derived tensor adjunction generated by a strong monoidal
localization comparison. -/
@[stacks 064M "strong-localization fixed-right derived adjunction"]
noncomputable abbrev adjunction (E : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
    DerivedTensor.Right.functor E ⊣ (ihom E) :=
  Counit.adjunction E (DerivedTensor.Right.Monoidal.Strong.sourceIso E).hom
    (DerivedTensor.Right.Monoidal.Strong.sourceIso_isLeftDerived E)

/-- Stacks 064M: the Hom equivalence for the strong-localization fixed-right derived adjunction. -/
@[stacks 064M "strong-localization fixed-right Hom equivalence"]
noncomputable abbrev homEquiv (E K N : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
  ((DerivedTensor.Right.functor E).obj K ⟶ N) ≃ (K ⟶ (ihom E).obj N) :=
  (adjunction E).homEquiv K N

/-- Stacks 064M: the inverse Hom equivalence for the strong-localization fixed-right derived
adjunction. -/
@[stacks 064M "strong-localization fixed-right uncurrying equivalence"]
noncomputable abbrev uncurryEquiv (E K N : DerivedCategory C)
    [DerivedTensor.Right.Has (C := C)] :
  (K ⟶ (ihom E).obj N) ≃ ((DerivedTensor.Right.functor E).obj K ⟶ N) :=
  (homEquiv E K N).symm

end Strong

end CategoryTheory.DerivedCategory.DerivedTensor.Right.Closed
