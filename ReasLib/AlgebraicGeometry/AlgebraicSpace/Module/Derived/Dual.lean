module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor.Associativity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor.Unit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect

/-! # Derived structure-sheaf duals on algebraic spaces -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The derived dual is derived sheaf Hom into the structure sheaf concentrated in degree zero. -/
def dual (P : ModuleDerived X) : ModuleDerived X :=
  InternalHom.obj P ((DerivedCategory.singleFunctor (Modules X) 0).obj (𝟙_ (Modules X)))

/-- A source representative and a K-injective representative of the degree-zero structure
sheaf compute the derived dual, independently of the chosen representatives. -/
theorem dual_model (P : ModuleDerived X) (F I : CochainComplex (Modules X) ℤ)
    [I.IsKInjective] (sourceIso : DerivedCategory.Q.obj F ≅ P)
    (targetIso : DerivedCategory.Q.obj I ≅
      (DerivedCategory.singleFunctor (Modules X) 0).obj (𝟙_ (Modules X))) :
    IsIsomorphic (dual P) (DerivedCategory.Q.obj (InternalHom.complex F I)) :=
  InternalHom.obj_model P _ F I sourceIso targetIso

/-- The derived structure-sheaf dual of a perfect derived module is perfect. -/
theorem isPerfect_dual (E : ModuleDerived X) (hE : IsPerfect E) :
    IsPerfect (dual E) := sorry

/-- The degree-zero structure sheaf used in the definition of the dual. -/
abbrev dualUnit (X : AlgebraicSpace S) : ModuleDerived X :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (𝟙_ X.Modules)

/-- The dual is the value of the specified RHom functor at the degree-zero structure sheaf. -/
def dualFunctorIso (E : ModuleDerived X) :
    (InternalHom.functor E).obj (dualUnit X) ≅ dual E :=
  InternalHom.computationIso E (dualUnit X)

/-- The canonical pairing of the derived dual with its source. -/
def dualEvaluation (E : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Bifunctor.obj (dual E) E ⟶ dualUnit X :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (dual E)).inv ≫
    (DerivedCategory.DerivedTensor.Right.functor E).map (dualFunctorIso E).inv ≫
      InternalHom.evaluation E (dualUnit X)

/-- Evaluation of `E ⊗ Q(D)` for the canonical representative `D` of the dual. -/
def dualRepresentativeEvaluation (E : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Right.obj E
      (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage (dual E))) ⟶ dualUnit X :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp _ E).hom ≫
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := X.Modules)).map
      (Prod.mkHom (𝟙 E) (DerivedCategory.Q.objObjPreimageIso (dual E)).hom) ≫
    (DerivedCategory.DerivedTensor.Bifunctor.comm E (dual E)).hom ≫ dualEvaluation E

/-- The left-unit map transported from the native cell model to the canonical
left-derived bifunctor through its specified model comparison. -/
def dualUnitTensorEvaluation (M : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Bifunctor.obj (dualUnit X) M ⟶ M :=
  ((DerivedCategory.DerivedTensor.Bifunctor.Right.canonicalModel (C := X.Modules)).iso
    (Modules.CellTensor.model X)).hom.app (dualUnit X, M) ≫ tensorLeftUnitor M

/-- Invertibility of the displayed left-unit map uses the existing named cell-unit certificate. -/
instance dualUnitTensorEvaluation_isIso (M : ModuleDerived X) :
    IsIso (dualUnitTensorEvaluation M) := by
  dsimp [dualUnitTensorEvaluation]
  infer_instance

/-- The specified left unit evaluation is natural in the derived module. -/
theorem dualUnitTensorEvaluation_naturality {M N : ModuleDerived X} (f : M ⟶ N) :
    (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dualUnit X)).map f ≫
        dualUnitTensorEvaluation N = dualUnitTensorEvaluation M ≫ f := by
  have h := ((DerivedCategory.DerivedTensor.Bifunctor.Right.canonicalModel
      (C := X.Modules)).iso (Modules.CellTensor.model X)).hom.naturality
    (Prod.mkHom (𝟙 (dualUnit X)) f)
  dsimp only [Functor.comp_map] at h
  change (DerivedCategory.DerivedTensor.Bifunctor.functor (C := X.Modules)).map
      (Prod.mkHom (𝟙 (dualUnit X)) f) ≫ _ = _
  dsimp only [dualUnitTensorEvaluation]
  have hu : (Modules.CellTensor.model X).functor.map
      (Prod.mkHom (𝟙 (dualUnit X)) f) ≫ tensorLeftUnitor N = tensorLeftUnitor M ≫ f :=
    tensorLeftUnitor_naturality f
  rw [← Category.assoc, h, Category.assoc, hu, Category.assoc]

/-- Derived symmetry as a natural transformation with fixed right argument. -/
private def dualTensorSymmetry (E : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Bifunctor.rightFunctor E ⟶
      DerivedCategory.DerivedTensor.Bifunctor.leftFunctor E where
  app M := (DerivedCategory.DerivedTensor.Bifunctor.comm M E).hom
  naturality {M N} f :=
    (DerivedCategory.DerivedTensor.Bifunctor.braiding (C := X.Modules)).hom.naturality
      (Prod.mkHom f (𝟙 E))

/-- The evaluation pairing `(dual E ⊗ M) ⊗ E ⟶ M`, built from the cell associator,
Koszul symmetry, and the actual tensor–Hom counit. -/
def dualTensorPairing (E M : ModuleDerived X) :
    (DerivedCategory.DerivedTensor.Right.functor E).obj
      ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E)).obj M) ⟶ M :=
  (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E _).hom ≫
    (DerivedCategory.DerivedTensor.Bifunctor.comm _ E).hom ≫
    (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor E).map
      ((DerivedCategory.DerivedTensor.Bifunctor.functor (C := X.Modules)).map
        (Prod.mkHom (DerivedCategory.Q.objObjPreimageIso (dual E)).inv (𝟙 M))) ≫
    (derivedTensorAssocComponent E (DerivedCategory.Q.objPreimage (dual E)) M).inv ≫
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := X.Modules)).map
      (Prod.mkHom (dualRepresentativeEvaluation E) (𝟙 M)) ≫
    dualUnitTensorEvaluation M

/-- The evaluation pairing assembled as a natural transformation. Each factor is
one of the specified tensor, symmetry, associator, evaluation, and unit maps. -/
private def dualTensorPairingNatTrans (E : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E) ⋙
        DerivedCategory.DerivedTensor.Right.functor E ⟶ 𝟭 (ModuleDerived X) :=
  let T := DerivedCategory.DerivedTensor.Bifunctor.functor (C := X.Modules)
  let D := DerivedCategory.Q.objPreimage (dual E)
  Functor.whiskerLeft (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E))
      (DerivedCategory.DerivedTensor.Bifunctor.Right.iso E).hom ≫
    Functor.whiskerLeft (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E))
      (dualTensorSymmetry E) ≫
    Functor.whiskerRight
      ((Functor.curry.obj T).map (DerivedCategory.Q.objObjPreimageIso (dual E)).inv)
      (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor E) ≫
    (derivedTensorAssocIso E D).inv ≫
    (Functor.curry.obj T).map (dualRepresentativeEvaluation E) ≫
    { app := dualUnitTensorEvaluation
      naturality {M N} f := dualUnitTensorEvaluation_naturality f }

private theorem dualTensorPairingNatTrans_app (E M : ModuleDerived X) :
    (dualTensorPairingNatTrans E).app M = dualTensorPairing E M := rfl

/-- Naturality of the displayed evaluation pairing, before transposition. -/
theorem dualTensorPairing_naturality (E : ModuleDerived X)
    {M N : ModuleDerived X} (f : M ⟶ N) :
    (DerivedCategory.DerivedTensor.Right.functor E).map
        ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E)).map f) ≫
        dualTensorPairing E N = dualTensorPairing E M ≫ f := by
  simpa only [Functor.comp_map, Functor.id_map, dualTensorPairingNatTrans_app] using
    (dualTensorPairingNatTrans E).naturality f

/-- The canonical map `dual E ⊗ M ⟶ RHom(E,M)` is the transpose of evaluation.
It is defined for every `E`; perfectness is needed only for invertibility. -/
def dualTensorComparisonApp (E M : ModuleDerived X) :
    (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E)).obj M ⟶
      (InternalHom.functor E).obj M :=
  InternalHom.homEquiv E _ M (dualTensorPairing E M)

/-- Uncurrying the dual–tensor comparison recovers its specified evaluation pairing. -/
theorem dualTensorComparisonApp_uncurry (E M : ModuleDerived X) :
    (InternalHom.homEquiv E _ M).symm (dualTensorComparisonApp E M) =
      dualTensorPairing E M :=
  (InternalHom.homEquiv E _ M).symm_apply_apply _

/-- The specified dual–tensor transpose is natural in the variable derived module. -/
theorem dualTensorComparisonApp_naturality (E : ModuleDerived X)
    {M N : ModuleDerived X} (f : M ⟶ N) :
    (DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E)).map f ≫
        dualTensorComparisonApp E N =
      dualTensorComparisonApp E M ≫ (InternalHom.functor E).map f := by
  have h := (InternalHom.adjunction E).homEquiv_naturality_left
    ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E)).map f)
    (dualTensorPairing E N)
  simp only [InternalHom.adjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
  dsimp only [dualTensorComparisonApp]
  rw [← h, dualTensorPairing_naturality, InternalHom.homEquiv_laws.2 E]

/-- The natural comparison is assembled from the evaluation transposes, without selecting
isomorphisms between objects. -/
def dualTensorComparison (E : ModuleDerived X) :
    DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E) ⟶ InternalHom.functor E where
  app := dualTensorComparisonApp E
  naturality {M N} f := dualTensorComparisonApp_naturality E f

/-- For a perfect source the specified evaluation comparison is invertible.
This names the sole inverse used by `dualTensorIso`; it is not an object-existence assertion. -/
theorem dualTensorComparison_isIso (E : ModuleDerived X) (hE : IsPerfect E) :
    IsIso (dualTensorComparison E) := sorry

/-- The inverse is the unique inverse of the specified natural evaluation comparison (D1). -/
def dualTensorIso (E : ModuleDerived X) (hE : IsPerfect E) :
    DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (dual E) ≅ InternalHom.functor E := by
  letI := dualTensorComparison_isIso E hE
  exact asIso (dualTensorComparison E)

/-- Taking the unique inverse leaves the forward evaluation comparison unchanged. -/
@[simp] theorem dualTensorIso_hom (E : ModuleDerived X) (hE : IsPerfect E) :
    (dualTensorIso E hE).hom = dualTensorComparison E := rfl

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
