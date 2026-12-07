module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback.VectorBundle
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.FiniteLocallyFree

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- Composition with vector-bundle flat pullback sends the zero class to zero. -/
theorem vectorBundleComposition_map_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    ((neg_add_cancel (r : ℤ)) ▸
      @comp S _ delta _ _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ _
        (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) f (-(r : ℤ)) (r : ℤ)
        (@flatPullback S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _
          (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) r
          (Scheme.AssociatedVectorBundle.overHomFlat X E P)
          (Scheme.AssociatedVectorBundle.overHomRelativeDimension X E r P)) (pointwiseZero delta f (r : ℤ))) =
      @pointwiseZero S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ ((Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) ≫ f) 0 := sorry

/-- Composition with vector-bundle flat pullback preserves pointwise addition. -/
theorem vectorBundleComposition_map_add
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] (c d : BivariantClass delta f (r : ℤ)) :
    ((neg_add_cancel (r : ℤ)) ▸
      @comp S _ delta _ _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ _
        (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) f (-(r : ℤ)) (r : ℤ)
        (@flatPullback S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _
          (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) r
          (Scheme.AssociatedVectorBundle.overHomFlat X E P)
          (Scheme.AssociatedVectorBundle.overHomRelativeDimension X E r P)) (pointwiseAdd delta f (r : ℤ) c d)) =
      @pointwiseAdd S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ ((Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) ≫ f) 0
        ((neg_add_cancel (r : ℤ)) ▸
      @comp S _ delta _ _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ _
        (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) f (-(r : ℤ)) (r : ℤ)
        (@flatPullback S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _
          (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) r
          (Scheme.AssociatedVectorBundle.overHomFlat X E P)
          (Scheme.AssociatedVectorBundle.overHomRelativeDimension X E r P)) c) ((neg_add_cancel (r : ℤ)) ▸
      @comp S _ delta _ _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ _
        (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) f (-(r : ℤ)) (r : ℤ)
        (@flatPullback S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _
          (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) r
          (Scheme.AssociatedVectorBundle.overHomFlat X E P)
          (Scheme.AssociatedVectorBundle.overHomRelativeDimension X E r P)) d) := sorry

/-- The additive map given by composition with flat pullback along a rank-`r` vector bundle. -/
noncomputable def vectorBundleComposition
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    BivariantClass delta f (r : ℤ) →+
      (@BivariantClass S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ ((Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) ≫ f) 0) where
  toFun := fun c ↦ ((neg_add_cancel (r : ℤ)) ▸
      @comp S _ delta _ _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _ _
        (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) f (-(r : ℤ)) (r : ℤ)
        (@flatPullback S _ delta _ _ _ (Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P) _
          (Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) r
          (Scheme.AssociatedVectorBundle.overHomFlat X E P)
          (Scheme.AssociatedVectorBundle.overHomRelativeDimension X E r P)) c)
  map_zero' := vectorBundleComposition_map_zero delta f E r P
  map_add' := vectorBundleComposition_map_add delta f E r P

/-- Composition with vector-bundle flat pullback is bijective on bivariant classes. -/
theorem vectorBundleComposition_isIso
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    IsIso (AddMonCat.ofHom (vectorBundleComposition delta f E r P)) := sorry

/-- Composition with vector-bundle flat pullback is bijective on bivariant classes. -/
theorem vectorBundleComposition_bijective
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    Function.Bijective (vectorBundleComposition delta f E r P) := by
  letI : IsIso (AddMonCat.ofHom (vectorBundleComposition delta f E r P)) :=
    vectorBundleComposition_isIso delta f E r P
  exact ConcreteCategory.bijective_of_isIso
    (AddMonCat.ofHom (vectorBundleComposition delta f E r P))

/-- The inverse of vector-bundle composition is the inverse of the specified additive
morphism in `AddMonCat`; no object or preimage is selected independently. -/
noncomputable def vectorBundleCompositionInverse
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    BivariantClass delta
      ((Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) ≫ f) 0 →+
      BivariantClass delta f (r : ℤ) := by
  letI : IsIso (AddMonCat.ofHom (vectorBundleComposition delta f E r P)) :=
    vectorBundleComposition_isIso delta f E r P
  exact (CategoryTheory.inv (AddMonCat.ofHom
    (vectorBundleComposition delta f E r P))).hom

/-- The specified inverse is a two-sided inverse for vector-bundle composition. -/
theorem vectorBundleComposition_comp_inverse
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ) [IsDimensionFunction delta]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) (E : X.left.Modules) (r : ℕ)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra E))
    [Scheme.IsRelativeSpectrumOver P] :
    letI : E.IsFiniteLocallyFree :=
      Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank r E
    letI : LocallyOfFiniteType
        (Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom)).hom :=
      Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P
    ∀ c : BivariantClass delta
      ((Over.homMk (Scheme.associatedVectorBundleπ E P) :
        Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom) ⟶ X) ≫ f) 0,
      vectorBundleComposition delta f E r P
        (vectorBundleCompositionInverse delta f E r P c) = c := by
  letI : E.IsFiniteLocallyFree :=
    Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank r E
  letI : LocallyOfFiniteType
      (Over.mk (Scheme.associatedVectorBundleπ E P ≫ X.hom)).hom :=
    Scheme.AssociatedVectorBundle.locallyOfFiniteTypeComp X E P
  letI : IsIso (AddMonCat.ofHom (vectorBundleComposition delta f E r P)) :=
    vectorBundleComposition_isIso delta f E r P
  intro c
  exact ConcreteCategory.congr_hom
    (Iso.inv_hom_id (CategoryTheory.asIso (AddMonCat.ofHom
      (vectorBundleComposition delta f E r P)))) c

end AlgebraicGeometry.BivariantClass
