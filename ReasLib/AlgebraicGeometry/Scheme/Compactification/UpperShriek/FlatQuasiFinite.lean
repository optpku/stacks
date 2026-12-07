module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.TorAmplitude

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

/-- The degree-zero cohomology module of the compactification model of `f⁺!𝒪_Y`. -/
noncomputable abbrev dualizingModule
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    RingedSpace.Modules (LocallyRingedSpace.toRingedSpace
      (Scheme.toLocallyRingedSpace X.obj.left)) :=
  RingedSpace.ModuleDerived.cohomologySheaf (dualizingObject f P A).obj 0

/-- The degree-zero dualizing module of a flat quasi-finite morphism is coherent. -/
theorem dualizingModule_isCoherent
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    (dualizingModule f P A).IsCoherent := sorry

/-- The degree-zero dualizing module of a flat quasi-finite morphism is flat over
the target. -/
theorem dualizingModule_isFlatOver
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    SheafOfModules.IsFlatOver (dualizingModule f P A) f.hom.left.toShHom := sorry

/-- The complex stored by the standard localization model of the dualizing object.
`objEquiv.symm` unwraps the stored localization object directly. -/
noncomputable abbrev dualizingComplex
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    CochainComplex X.obj.left.toRingedSpace.Modules ℤ :=
  (CategoryTheory.Localization.Construction.objEquiv
    (HomologicalComplex.quasiIso X.obj.left.toRingedSpace.Modules (ComplexShape.up ℤ))).symm
    (dualizingObject f P A).obj

/-- The canonical projection from the upper truncation to its degree-zero
homology, followed by the homology map of the truncation inclusion. -/
noncomputable def dualizingTruncationToSingle
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    (dualizingComplex f P A).truncLE 0 ⟶
      (HomologicalComplex.single X.obj.left.toRingedSpace.Modules (ComplexShape.up ℤ) 0).obj
        (dualizingModule f P A) := by
  let K := dualizingComplex f P A
  let L := K.truncLE 0
  let e := L.isoHomologyι 0 1 (by apply ComplexShape.next_eq'; rfl)
    ((L.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _)
  let g := e.inv ≫ HomologicalComplex.homologyMap (K.ιTruncLE 0) 0 ≫
    (DerivedCategory.homologyFunctorFactors X.obj.left.toRingedSpace.Modules 0).inv.app K
  exact HomologicalComplex.mkHomToSingle (L.pOpcycles 0 ≫ g)
    (fun i _ ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t ≫ g) (L.d_pOpcycles i 0)).trans (Limits.zero_comp)))

/-- For a flat quasi-finite morphism, the canonical upper-truncation inclusion
of its dualizing complex becomes invertible in the derived category. -/
theorem dualizingObject_truncLE_ι_isIso
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    IsIso (DerivedCategory.Q.map ((dualizingComplex f P A).ιTruncLE 0)) := sorry

/-- The canonical degree-zero comparison: invert the specified truncation
inclusion and then apply the homology projection. -/
noncomputable def dualizingObjectToSingle
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    (dualizingObject f P A).obj ⟶
      (DerivedCategory.singleFunctor X.obj.left.toRingedSpace.Modules 0).obj (dualizingModule f P A) := by
  letI := dualizingObject_truncLE_ι_isIso f P A
  exact (asIso (DerivedCategory.Q.map ((dualizingComplex f P A).ιTruncLE 0))).inv ≫
    DerivedCategory.Q.map (dualizingTruncationToSingle f P A)

/-- The specified degree-zero comparison is invertible for a flat quasi-finite
morphism. This is the concentration-in-degree-zero assertion. -/
theorem dualizingObjectToSingle_isIso
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    IsIso (dualizingObjectToSingle f P A) := sorry

/-- The compactification model is canonically identified with its degree-zero
cohomology module by the specified truncation comparison. -/
noncomputable def dualizingObjectIsoSingle
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    (dualizingObject f P A).obj ≅
      (DerivedCategory.singleFunctor X.obj.left.toRingedSpace.Modules 0).obj (dualizingModule f P A) := by
  letI := dualizingObjectToSingle_isIso f P A
  exact asIso (dualizingObjectToSingle f P A)

/-- Compatibility form of the canonical degree-zero identification. -/
theorem dualizingObject_isomorphic_single_dualizingModule
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    IsIsomorphic (dualizingObject f P A).obj
      ((DerivedCategory.singleFunctor X.obj.left.Modules 0).obj (dualizingModule f P A)) :=
  ⟨dualizingObjectIsoSingle f P A⟩

/-- A flat quasi-finite morphism has a coherent relative-flat dualizing module
whose degree-zero placement represents its compactification dualizing object. -/
theorem exists_dualizingModule_of_flat_quasiFinite
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Flat f.hom.left] [Scheme.Hom.QuasiFinite f.hom.left]
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P)) :
    ∃ ω : RingedSpace.Modules X.obj.left.toRingedSpace,
      ω.IsCoherent ∧
        SheafOfModules.IsFlatOver ω f.hom.left.toShHom ∧
          IsIsomorphic (dualizingObject f P A).obj
            ((DerivedCategory.singleFunctor X.obj.left.Modules 0).obj ω) :=
  ⟨dualizingModule f P A, dualizingModule_isCoherent f P A,
    dualizingModule_isFlatOver f P A,
    dualizingObject_isomorphic_single_dualizingModule f P A⟩

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
