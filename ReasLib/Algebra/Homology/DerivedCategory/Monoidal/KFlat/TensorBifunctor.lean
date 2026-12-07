module

public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.Resolution
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor

/-!
# The K-flat tensor and the canonical derived tensor bifunctor

This file is the bridge between the tensor bifunctor on the full K-flat
subcategory and the two-variable left-derived tensor.  The source and the
comparison are fixed by the owners of those constructions; in particular no
model or isomorphism is supplied as an input.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.KFlat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [HomotopyCategory.KFlat.TensorDescends (C := C)]
variable [IsLocalization (C := C)]
variable [DerivedTensor.Bifunctor.Has (C := C)]

/-- The actual tensor bifunctor supplied by `KFlat.monoidalCategory`, followed by
the canonical K-flat localization. -/
@[stacks 0FPB "K-flat tensor model"]
noncomputable abbrev tensorModel :
    HomotopyCategory.KFlat C × HomotopyCategory.KFlat C ⥤ DerivedCategory C :=
  MonoidalCategory.tensor (HomotopyCategory.KFlat C) ⋙ localizationFunctor (C := C)

/-- The pair of canonical K-flat localization functors. -/
@[stacks 0FPB "K-flat pair localization"]
noncomputable abbrev pairLocalization :
    HomotopyCategory.KFlat C × HomotopyCategory.KFlat C ⥤
      DerivedCategory C × DerivedCategory C :=
  (localizationFunctor (C := C)).prod (localizationFunctor (C := C))

/-- The canonical two-variable derived tensor restricted to K-flat inputs. -/
@[stacks 0FPB "derived tensor on K-flat inputs"]
noncomputable abbrev derivedTensorOnKFlat :
    HomotopyCategory.KFlat C × HomotopyCategory.KFlat C ⥤ DerivedCategory C :=
  pairLocalization (C := C) ⋙ DerivedTensor.Bifunctor.functor (C := C)

/-- The canonical counit on two K-flat inputs, transported through the tensor
comparison of the K-flat localization. -/
@[stacks 0FPB "K-flat derived tensor counit transport"]
noncomputable abbrev counitTransport (P Q : HomotopyCategory.KFlat C) :
    (derivedTensorOnKFlat (C := C)).obj (P, Q) ⟶
      ((localizationFunctor (C := C)).obj P ⊗
        (localizationFunctor (C := C)).obj Q) :=
  DerivedTensor.Bifunctor.counitApp (C := C) P.obj Q.obj ≫
    (mapTensorIso (C := C) P Q).inv

/-- On K-flat inputs the canonical derived-tensor counit is invertible.  This
is the only proposition needed to turn the canonical counit into comparison
data; the data itself is obtained from that named fact by `asIso`. -/
@[stacks 0FPB "K-flat derived tensor counit isomorphism"]
theorem counitApp_isIso_of_kFlat (P Q : HomotopyCategory.KFlat C) :
    IsIso (DerivedTensor.Bifunctor.counitApp (C := C) P.obj Q.obj) := by
  sorry

@[stacks 0FPB "K-flat derived tensor counit transport isomorphism"]
theorem counitTransport_isIso (P Q : HomotopyCategory.KFlat C) :
    IsIso (counitTransport (C := C) P Q) := by
  exact IsIso.comp_isIso'
    (counitApp_isIso_of_kFlat (C := C) P Q)
    (Iso.isIso_inv (mapTensorIso (C := C) P Q))

/-- The canonical comparison, from the derived bifunctor to the tensor model
on the K-flat subcategory. -/
@[stacks 0FPB "K-flat tensor model comparison component"]
noncomputable def comparisonApp (P Q : HomotopyCategory.KFlat C) :
    (derivedTensorOnKFlat (C := C)).obj (P, Q) ≅
      (tensorModel (C := C)).obj (P, Q) := by
  letI := counitTransport_isIso (C := C) P Q
  exact asIso (counitTransport (C := C) P Q) ≪≫ mapTensorIso (C := C) P Q

@[simp, reassoc, stacks 0FPB "K-flat tensor comparison hom formula"]
theorem comparisonApp_hom (P Q : HomotopyCategory.KFlat C) :
    (comparisonApp (C := C) P Q).hom =
      counitTransport (C := C) P Q ≫
        (mapTensorIso (C := C) P Q).hom := by
  letI := counitTransport_isIso (C := C) P Q
  rfl

/-- Naturality of the canonical K-flat tensor comparison. -/
@[stacks 0FPB "K-flat tensor model comparison naturality"]
theorem comparisonApp_naturality
    {P P' Q Q' : HomotopyCategory.KFlat C}
    (f : P ⟶ P') (g : Q ⟶ Q') :
    (derivedTensorOnKFlat (C := C)).map (Prod.mkHom f g) ≫
        (comparisonApp (C := C) P' Q').hom =
      (comparisonApp (C := C) P Q).hom ≫
        (tensorModel (C := C)).map (Prod.mkHom f g) := by
  sorry

/-- The specified natural isomorphism between the canonical K-flat tensor
model and the canonical two-variable derived tensor. -/
@[stacks 0FPB "K-flat tensor and derived bifunctor comparison"]
noncomputable def tensorBifunctorComparison :
    derivedTensorOnKFlat (C := C) ≅ tensorModel (C := C) :=
  NatIso.ofComponents (fun X => comparisonApp (C := C) X.1 X.2)
    (fun {X Y} f => by
      rcases X with ⟨P, Q⟩
      rcases Y with ⟨P', Q'⟩
      exact comparisonApp_naturality (C := C) f.1 f.2)

@[simp, reassoc, stacks 0FPB "K-flat tensor comparison counit formula"]
theorem comparisonApp_hom_eq_counit_transport (P Q : HomotopyCategory.KFlat C) :
    (comparisonApp (C := C) P Q).hom ≫ (mapTensorIso (C := C) P Q).inv =
      counitTransport (C := C) P Q := by
  letI := counitTransport_isIso (C := C) P Q
  change (asIso (counitTransport (C := C) P Q) ≪≫ mapTensorIso (C := C) P Q).hom ≫
      (mapTensorIso (C := C) P Q).inv = counitTransport (C := C) P Q
  simp

end CategoryTheory.DerivedCategory.KFlat
