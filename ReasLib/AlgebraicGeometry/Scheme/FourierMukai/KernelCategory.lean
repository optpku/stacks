module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.FlatCoefficients
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDiagonal
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- A smooth proper scheme over a fixed base scheme. -/
def FourierMukaiObject (S : Scheme.{u}) :=
  {A : Over S // Smooth A.hom ∧ IsProper A.hom}

/-- A smooth proper morphism defines a smooth proper object over its target. -/
def FourierMukaiObject.mk {S : Scheme.{u}} (scheme : Scheme.{u})
    (hom : scheme ⟶ S) (smooth : Smooth hom) (proper : IsProper hom) :
    FourierMukaiObject S :=
  ⟨Over.mk hom, ⟨smooth, proper⟩⟩

/-- The underlying scheme of a smooth proper object over a base. -/
def FourierMukaiObject.scheme {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Scheme.{u} :=
  X.1.left

/-- The structure morphism of a smooth proper object to its base. -/
def FourierMukaiObject.hom {S : Scheme.{u}} (X : FourierMukaiObject S) :
    X.scheme ⟶ S :=
  X.1.hom

/-- The structure morphism of a smooth proper object is smooth. -/
@[reducible]
def FourierMukaiObject.smooth {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Smooth X.hom :=
  X.2.1

/-- The structure morphism of a smooth proper object is proper. -/
@[reducible]
def FourierMukaiObject.proper {S : Scheme.{u}} (X : FourierMukaiObject S) :
    IsProper X.hom :=
  X.2.2

/-- The structure morphism of an object over a base is smooth and proper. -/
theorem FourierMukaiObject.spec {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Smooth X.hom ∧ IsProper X.hom :=
  ⟨X.smooth, X.proper⟩

/-- Isomorphism classes of perfect derived kernels on the fibre product of two objects. -/
abbrev fourierMukaiHom {S : Scheme.{u}} (X Y : FourierMukaiObject S) : Type _ :=
  isomorphismClasses.obj (Cat.of
    (@RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace))

/-- Fourier--Mukai morphisms are isomorphism classes of perfect kernels. -/
theorem fourierMukaiHom_eq {S : Scheme.{u}} (X Y : FourierMukaiObject S) :
    fourierMukaiHom X Y =
      isomorphismClasses.obj (Cat.of
        (@RingedSpace.ModuleDerived.Perfect
          (Limits.pullback X.hom Y.hom).toRingedSpace)) := rfl

/-- The relative diagonal kernel of a smooth proper object is perfect. -/
theorem FourierMukaiObject.diagonalKernel_isPerfect
    {S : Scheme.{u}} (X : FourierMukaiObject S) :
    RingedSpace.ModuleDerived.IsPerfect
      (Scheme.FourierMukai.relativeDiagonalKernel X.hom) := sorry

/-- The canonical perfect identity kernel of a Fourier--Mukai object. -/
noncomputable def FourierMukaiObject.diagonalKernel
    {S : Scheme.{u}} (X : FourierMukaiObject S) :
    @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom X.hom).toRingedSpace :=
  ⟨Scheme.FourierMukai.relativeDiagonalKernel X.hom,
    FourierMukaiObject.diagonalKernel_isPerfect X⟩

/-- The underlying object of the identity kernel is the relative diagonal pushforward. -/
theorem FourierMukaiObject.diagonalKernel_obj
    {S : Scheme.{u}} (X : FourierMukaiObject S) :
    (FourierMukaiObject.diagonalKernel X).obj =
      Scheme.FourierMukai.relativeDiagonalKernel X.hom := rfl

/-- The identity morphism represented by the canonical relative diagonal kernel. -/
noncomputable def FourierMukaiObject.diagonalKernelClass
    {S : Scheme.{u}} (X : FourierMukaiObject S) : fourierMukaiHom X X :=
  Quotient.mk'' (FourierMukaiObject.diagonalKernel X)

/-- The canonical triple fibre product used to convolve two relative kernels. -/
noncomputable def FourierMukaiObject.tripleProduct
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) : Scheme.{u} :=
  Limits.pullback
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

/-- The first projection from the canonical triple product to `X ×_S Y`. -/
noncomputable def FourierMukaiObject.convolutionP12
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Limits.pullback X.hom Y.hom :=
  Limits.pullback.fst
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

/-- The last projection from the canonical triple product to `Z`. -/
noncomputable def FourierMukaiObject.convolutionP3
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Z.scheme :=
  Limits.pullback.snd
    (Limits.pullback.fst X.hom Y.hom ≫ X.hom) Z.hom

/-- The defining projections of the canonical triple product commute over `S`. -/
theorem FourierMukaiObject.tripleProduct_condition
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.convolutionP12 X Y Z ≫
        (Limits.pullback.fst X.hom Y.hom ≫ X.hom) =
      FourierMukaiObject.convolutionP3 X Y Z ≫ Z.hom :=
  Limits.pullback.condition

/-- The two legs used to define the projection to `Y ×_S Z` are compatible. -/
theorem FourierMukaiObject.convolutionP23_condition
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    (FourierMukaiObject.convolutionP12 X Y Z ≫
      Limits.pullback.snd X.hom Y.hom) ≫ Y.hom =
      FourierMukaiObject.convolutionP3 X Y Z ≫ Z.hom := by
  rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
  exact FourierMukaiObject.tripleProduct_condition X Y Z

/-- The canonical projection from the triple product to `Y ×_S Z`. -/
noncomputable def FourierMukaiObject.convolutionP23
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Limits.pullback Y.hom Z.hom :=
  Limits.pullback.lift
    (FourierMukaiObject.convolutionP12 X Y Z ≫
      Limits.pullback.snd X.hom Y.hom)
    (FourierMukaiObject.convolutionP3 X Y Z)
    (FourierMukaiObject.convolutionP23_condition X Y Z)

/-- The first leg of the projection to `Y ×_S Z` is the expected composite. -/
theorem FourierMukaiObject.convolutionP23_fst
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.convolutionP23 X Y Z ≫
        Limits.pullback.fst Y.hom Z.hom =
      FourierMukaiObject.convolutionP12 X Y Z ≫
        Limits.pullback.snd X.hom Y.hom := by
  apply Limits.pullback.lift_fst

/-- The two legs used to define the projection to `X ×_S Z` are compatible. -/
theorem FourierMukaiObject.convolutionP13_condition
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    (FourierMukaiObject.convolutionP12 X Y Z ≫
      Limits.pullback.fst X.hom Y.hom) ≫ X.hom =
      FourierMukaiObject.convolutionP3 X Y Z ≫ Z.hom := by
  rw [Category.assoc]
  exact FourierMukaiObject.tripleProduct_condition X Y Z

/-- The canonical projection from the triple product to `X ×_S Z`. -/
noncomputable def FourierMukaiObject.convolutionP13
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.tripleProduct X Y Z ⟶ Limits.pullback X.hom Z.hom :=
  Limits.pullback.lift
    (FourierMukaiObject.convolutionP12 X Y Z ≫
      Limits.pullback.fst X.hom Y.hom)
    (FourierMukaiObject.convolutionP3 X Y Z)
    (FourierMukaiObject.convolutionP13_condition X Y Z)

/-- The first leg of the projection to `X ×_S Z` is the expected composite. -/
theorem FourierMukaiObject.convolutionP13_fst
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    FourierMukaiObject.convolutionP13 X Y Z ≫
        Limits.pullback.fst X.hom Z.hom =
      FourierMukaiObject.convolutionP12 X Y Z ≫
        Limits.pullback.fst X.hom Y.hom := by
  apply Limits.pullback.lift_fst

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the middle factor of the triple product is a base change of `Y ⟶ S`. -/
theorem FourierMukaiObject.convolutionP13_isPullback
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S) :
    IsPullback
      (FourierMukaiObject.convolutionP12 X Y Z ≫ Limits.pullback.snd X.hom Y.hom)
      (FourierMukaiObject.convolutionP13 X Y Z)
      Y.hom (Limits.pullback.fst X.hom Z.hom ≫ X.hom) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
      ← FourierMukaiObject.convolutionP13_fst, Category.assoc]
  · intro T φ φ' h₂ h₁
    apply Limits.pullback.hom_ext
    · apply Limits.pullback.hom_ext
      · have h := congrArg (fun m => m ≫ Limits.pullback.fst X.hom Z.hom) h₁
        simpa only [Category.assoc, FourierMukaiObject.convolutionP13_fst,
          FourierMukaiObject.convolutionP12] using h
      · simpa only [Category.assoc, FourierMukaiObject.convolutionP12] using h₂
    · have h := congrArg (fun m => m ≫ Limits.pullback.snd X.hom Z.hom) h₁
      simpa only [FourierMukaiObject.convolutionP13, Category.assoc,
        Limits.pullback.lift_snd, FourierMukaiObject.convolutionP3] using h
  · intro T a b h
    let c : T ⟶ Limits.pullback X.hom Y.hom :=
      Limits.pullback.lift (b ≫ Limits.pullback.fst X.hom Z.hom) a
        (by simpa only [Category.assoc] using h.symm)
    let l : T ⟶ FourierMukaiObject.tripleProduct X Y Z :=
      Limits.pullback.lift c (b ≫ Limits.pullback.snd X.hom Z.hom) (by
        dsimp [c]
        rw [← Category.assoc, Limits.pullback.lift_fst, Category.assoc,
          Limits.pullback.condition, ← Category.assoc])
    refine ⟨l, ?_, ?_⟩
    · simp only [l, c, FourierMukaiObject.convolutionP12,
        Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]
    · apply Limits.pullback.hom_ext <;>
        simp only [l, c, FourierMukaiObject.convolutionP13,
          FourierMukaiObject.convolutionP12, FourierMukaiObject.convolutionP3, Category.assoc,
          Limits.pullback.lift_fst_assoc,
          Limits.pullback.lift_fst, Limits.pullback.lift_snd]

/-- The explicit derived pullback--tensor--pushforward convolution of two perfect kernels. -/
noncomputable def FourierMukaiObject.convolutionKernelUnderlying
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (L : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace) :
    RingedSpace.ModuleDerived (Limits.pullback X.hom Z.hom).toRingedSpace :=
  Scheme.FourierMukai.convolutionKernel X.hom Y.hom Z.hom
    (FourierMukaiObject.convolutionP12 X Y Z)
    (FourierMukaiObject.convolutionP23 X Y Z)
    (FourierMukaiObject.convolutionP13 X Y Z) K.obj L.obj

/-- The canonical convolution of perfect kernels is perfect. -/
theorem FourierMukaiObject.convolutionKernelUnderlying_isPerfect
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (L : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace) :
    RingedSpace.ModuleDerived.IsPerfect
      (FourierMukaiObject.convolutionKernelUnderlying X Y Z K L) := by
  letI : Smooth (FourierMukaiObject.convolutionP13 X Y Z) :=
    MorphismProperty.of_isPullback (FourierMukaiObject.convolutionP13_isPullback X Y Z)
      Y.smooth
  letI : IsProper (FourierMukaiObject.convolutionP13 X Y Z) :=
    MorphismProperty.of_isPullback (FourierMukaiObject.convolutionP13_isPullback X Y Z)
      Y.proper
  exact Scheme.ModuleDerived.pushforward_isPerfect_of_isPerfect
    (FourierMukaiObject.convolutionP13 X Y Z) _
    (RingedSpace.ModuleDerived.IsPerfect.tensor
      (RingedSpace.modulePullbackDerived_isPerfect _ K.obj K.property)
      (RingedSpace.modulePullbackDerived_isPerfect _ L.obj L.property))

/-- The canonical convolution as a perfect derived kernel. -/
noncomputable def FourierMukaiObject.convolutionKernel
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (L : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace) :
    @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Z.hom).toRingedSpace :=
  ⟨FourierMukaiObject.convolutionKernelUnderlying X Y Z K L,
    FourierMukaiObject.convolutionKernelUnderlying_isPerfect X Y Z K L⟩

/-- The underlying object of canonical convolution is the explicit derived convolution kernel. -/
theorem FourierMukaiObject.convolutionKernel_obj
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (L : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace) :
    (FourierMukaiObject.convolutionKernel X Y Z K L).obj =
      FourierMukaiObject.convolutionKernelUnderlying X Y Z K L := rfl

/-- Convolution carries isomorphic pairs of kernels to isomorphic kernels. -/
theorem FourierMukaiObject.convolutionKernel_respects
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K K' : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (hK : CategoryTheory.IsIsomorphic K K')
    (L L' : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace)
    (hL : CategoryTheory.IsIsomorphic L L') :
    CategoryTheory.IsIsomorphic
      (FourierMukaiObject.convolutionKernel X Y Z K L)
      (FourierMukaiObject.convolutionKernel X Y Z K' L') := by
  obtain ⟨eK⟩ := hK
  obtain ⟨eL⟩ := hL
  let p12 := RingedSpace.modulePullbackDerived
    (FourierMukaiObject.convolutionP12 X Y Z).toLRSHom.toShHom
  let p23 := RingedSpace.modulePullbackDerived
    (FourierMukaiObject.convolutionP23 X Y Z).toLRSHom.toShHom
  let p13 := RingedSpace.moduleDerivedPushforward
    (FourierMukaiObject.convolutionP13 X Y Z).toShHom
  letI := RingedSpace.ModuleDerived.modulesHasKFlatResolutions
    (FourierMukaiObject.tripleProduct X Y Z).toRingedSpace
  obtain ⟨e, _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight (p23.obj L.obj)
  obtain ⟨e', _⟩ :=
    DerivedCategory.DerivedTensor.Right.KFlat.exists_functorIsoTensorRight (p23.obj L'.obj)
  exact ⟨ObjectProperty.isoMk _ (p13.mapIso
    (e.app (p12.obj K.obj) ≪≫
      MonoidalCategory.tensorIso
        (p12.mapIso (RingedSpace.ModuleDerived.Perfect.ι.mapIso eK))
        (p23.mapIso (RingedSpace.ModuleDerived.Perfect.ι.mapIso eL)) ≪≫
      (e'.app (p12.obj K'.obj)).symm))⟩

/-- Composition of Fourier--Mukai morphisms, induced by canonical derived convolution. -/
noncomputable def FourierMukaiObject.derivedConvolution
    {S : Scheme.{u}} {X Y Z : FourierMukaiObject S} :
    fourierMukaiHom X Y → fourierMukaiHom Y Z → fourierMukaiHom X Z :=
  Quotient.map₂ (FourierMukaiObject.convolutionKernel X Y Z)
    (FourierMukaiObject.convolutionKernel_respects X Y Z)

/-- Derived convolution sends represented classes to the class of the explicit convolution. -/
theorem FourierMukaiObject.derivedConvolution_mk
    {S : Scheme.{u}} (X Y Z : FourierMukaiObject S)
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace)
    (L : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback Y.hom Z.hom).toRingedSpace) :
    FourierMukaiObject.derivedConvolution (Quotient.mk'' K) (Quotient.mk'' L) =
      Quotient.mk'' (FourierMukaiObject.convolutionKernel X Y Z K L) := rfl

/-- Derived convolution is left-unital for the canonical diagonal kernel. -/
theorem FourierMukaiObject.diagonalKernelClass_comp
    {S : Scheme.{u}} {X Y : FourierMukaiObject S} (K : fourierMukaiHom X Y) :
    FourierMukaiObject.derivedConvolution
      (FourierMukaiObject.diagonalKernelClass X) K = K := sorry

/-- Derived convolution is right-unital for the canonical diagonal kernel. -/
theorem FourierMukaiObject.comp_diagonalKernelClass
    {S : Scheme.{u}} {X Y : FourierMukaiObject S} (K : fourierMukaiHom X Y) :
    FourierMukaiObject.derivedConvolution K
      (FourierMukaiObject.diagonalKernelClass Y) = K := sorry

/-- Canonical derived convolution is associative on kernel isomorphism classes. -/
theorem FourierMukaiObject.derivedConvolution_assoc
    {S : Scheme.{u}} {W X Y Z : FourierMukaiObject S}
    (K : fourierMukaiHom W X) (L : fourierMukaiHom X Y)
    (M : fourierMukaiHom Y Z) :
    FourierMukaiObject.derivedConvolution
      (FourierMukaiObject.derivedConvolution K L) M =
      FourierMukaiObject.derivedConvolution K
        (FourierMukaiObject.derivedConvolution L M) := sorry

/-- The category whose morphisms are perfect-kernel isomorphism classes and whose composition is
canonical derived convolution. -/
noncomputable instance fourierMukaiObjectCategory (S : Scheme.{u}) :
    Category (FourierMukaiObject S) where
  toCategoryStruct :=
    { toQuiver := Quiver.mk fourierMukaiHom
      id := FourierMukaiObject.diagonalKernelClass
      comp := FourierMukaiObject.derivedConvolution }
  id_comp := FourierMukaiObject.diagonalKernelClass_comp
  comp_id := FourierMukaiObject.comp_diagonalKernelClass
  assoc := FourierMukaiObject.derivedConvolution_assoc

/-- The categorical identity is represented by the canonical relative diagonal kernel. -/
theorem fourierMukaiObject_id {S : Scheme.{u}} (X : FourierMukaiObject S) :
    𝟙 X =
      FourierMukaiObject.diagonalKernelClass X := rfl

/-- Smoothness of the canonical pullback object. -/
theorem FourierMukaiObject.baseChange_smooth
    {S S' : Scheme.{u}} (g : S' ⟶ S) (X : FourierMukaiObject S) :
    Smooth (Limits.pullback.fst g X.hom) :=
  MorphismProperty.pullback_fst g X.hom X.smooth

/-- Properness of the canonical pullback object. -/
theorem FourierMukaiObject.baseChange_proper
    {S S' : Scheme.{u}} (g : S' ⟶ S) (X : FourierMukaiObject S) :
    IsProper (Limits.pullback.fst g X.hom) :=
  MorphismProperty.pullback_fst g X.hom X.proper

/-- The canonical base-changed smooth proper scheme. -/
@[reducible]
noncomputable def FourierMukaiObject.baseChange
    {S S' : Scheme.{u}} (g : S' ⟶ S) (X : FourierMukaiObject S) :
    FourierMukaiObject S' :=
  FourierMukaiObject.mk (Limits.pullback g X.hom) (Limits.pullback.fst g X.hom)
    (FourierMukaiObject.baseChange_smooth g X) (FourierMukaiObject.baseChange_proper g X)

/-- The projection from the base-changed object to the original object. -/
noncomputable def FourierMukaiObject.baseChangeArrow
    {S S' : Scheme.{u}} (g : S' ⟶ S) (X : FourierMukaiObject S) :
    (FourierMukaiObject.baseChange g X).scheme ⟶ X.scheme :=
  Limits.pullback.snd g X.hom

/-- The square defining the canonical base change is cartesian. -/
theorem FourierMukaiObject.baseChange_isPullback
    {S S' : Scheme.{u}} (g : S' ⟶ S) (X : FourierMukaiObject S) :
    IsPullback (FourierMukaiObject.baseChangeArrow g X)
      (FourierMukaiObject.baseChange g X).hom X.hom g :=
  (IsPullback.of_hasPullback g X.hom).flip

/-- The two legs of the product comparison satisfy the pullback compatibility equation. -/
theorem FourierMukaiObject.productComparison_condition
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    (X Y : FourierMukaiObject S) :
    (Limits.pullback.fst (FourierMukaiObject.baseChange g X).hom
      (FourierMukaiObject.baseChange g Y).hom ≫
        FourierMukaiObject.baseChangeArrow g X) ≫ X.hom =
        (Limits.pullback.snd (FourierMukaiObject.baseChange g X).hom
          (FourierMukaiObject.baseChange g Y).hom ≫
            FourierMukaiObject.baseChangeArrow g Y) ≫ Y.hom := by
  calc
    _ = (Limits.pullback.fst (FourierMukaiObject.baseChange g X).hom
        (FourierMukaiObject.baseChange g Y).hom ≫
          (FourierMukaiObject.baseChange g X).hom) ≫ g := by
      change (_ ≫ Limits.pullback.snd g X.hom) ≫ X.hom = _
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
      rfl
    _ = (Limits.pullback.snd (FourierMukaiObject.baseChange g X).hom
        (FourierMukaiObject.baseChange g Y).hom ≫
          (FourierMukaiObject.baseChange g Y).hom) ≫ g :=
      congrArg (fun f => f ≫ g) Limits.pullback.condition
    _ = _ := by
      change (_ ≫ Limits.pullback.fst g Y.hom) ≫ g = _
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
      rfl

/-- The product comparison map is the pullback lift induced by the two base-change projections. -/
noncomputable def FourierMukaiObject.productComparison
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    (X Y : FourierMukaiObject S) :
    Limits.pullback (FourierMukaiObject.baseChange g X).hom
        (FourierMukaiObject.baseChange g Y).hom ⟶
      Limits.pullback X.hom Y.hom :=
  Limits.pullback.lift
    (Limits.pullback.fst (FourierMukaiObject.baseChange g X).hom
      (FourierMukaiObject.baseChange g Y).hom ≫
        FourierMukaiObject.baseChangeArrow g X)
    (Limits.pullback.snd (FourierMukaiObject.baseChange g X).hom
      (FourierMukaiObject.baseChange g Y).hom ≫
        FourierMukaiObject.baseChangeArrow g Y)
    (FourierMukaiObject.productComparison_condition g X Y)

/-- Derived pullback of a perfect kernel along the canonical comparison of relative products. -/
noncomputable def FourierMukaiObject.modulePullbackKernel
    {S S' : Scheme.{u}} (g : S' ⟶ S) {X Y : FourierMukaiObject S}
    (K : @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback X.hom Y.hom).toRingedSpace) :
    @RingedSpace.ModuleDerived.Perfect
      (Limits.pullback (FourierMukaiObject.baseChange g X).hom
        (FourierMukaiObject.baseChange g Y).hom).toRingedSpace :=
  (RingedSpace.modulePullbackPerfect
      ((FourierMukaiObject.productComparison g X Y).toLRSHom.toShHom)).obj K

/-- The derived pullback map on Fourier--Mukai kernel classes. -/
noncomputable def FourierMukaiObject.mapKernel
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    (X Y : FourierMukaiObject S) (K : fourierMukaiHom X Y) :
    fourierMukaiHom (FourierMukaiObject.baseChange g X)
      (FourierMukaiObject.baseChange g Y) :=
  (Functor.isoClassesMap
      (RingedSpace.modulePullbackPerfect
        ((FourierMukaiObject.productComparison g X Y).toLRSHom.toShHom))) K

/-- Derived pullback sends the canonical diagonal identity kernel to the diagonal identity kernel. -/
theorem FourierMukaiObject.mapKernel_id
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    (X : FourierMukaiObject S) :
    FourierMukaiObject.mapKernel g X X (𝟙 X) =
      𝟙 (FourierMukaiObject.baseChange g X) := sorry

/-- Derived pullback preserves convolution of Fourier--Mukai kernels. -/
theorem FourierMukaiObject.mapKernel_comp
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    {X Y Z : FourierMukaiObject S}
    (f : fourierMukaiHom X Y) (h : fourierMukaiHom Y Z) :
    FourierMukaiObject.mapKernel g X Z (FourierMukaiObject.derivedConvolution f h) =
      FourierMukaiObject.derivedConvolution
        (FourierMukaiObject.mapKernel g X Y f)
        (FourierMukaiObject.mapKernel g Y Z h) := sorry

/-- The functor induced by base change on smooth proper Fourier--Mukai objects and perfect-kernel
isomorphism classes. -/
noncomputable def fourierMukaiKernelBaseChange
    {S S' : Scheme.{u}} (g : S' ⟶ S) :
    FourierMukaiObject S ⥤ FourierMukaiObject S' where
  obj := FourierMukaiObject.baseChange g
  map {X Y} f := FourierMukaiObject.mapKernel g X Y f
  map_id := FourierMukaiObject.mapKernel_id g
  map_comp := FourierMukaiObject.mapKernel_comp g

/-- The base-change functor acts on objects by the canonical pullback construction. -/
theorem fourierMukaiKernelBaseChange_obj
    {S S' : Scheme.{u}} (g : S' ⟶ S)
    (X : FourierMukaiObject S) :
    (fourierMukaiKernelBaseChange g).obj X =
      FourierMukaiObject.baseChange g X := rfl
