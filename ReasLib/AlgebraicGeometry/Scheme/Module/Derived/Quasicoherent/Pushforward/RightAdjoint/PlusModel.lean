module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pushforward.Composition
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import ReasLib.CategoryTheory.Adjunction.BaseChange.Isomorphism
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Composition.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.Rigidity

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- A bounded-below model of a right adjoint to derived pushforward, together with its
comparison to the chosen unbounded right adjoint. -/
structure PlusRightAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] where
  /-- The chosen right adjoint on unbounded derived categories. -/
  right : DerivedQCoh Y ⥤ DerivedQCoh X
  /-- The adjunction exhibiting `right` as the right adjoint to derived pushforward. -/
  adjunction : pushforwardCohomologyIn f ⊣ right
  /-- The bounded-below restriction of the chosen right adjoint. -/
  plus : Plus Y ⥤ Plus X
  /-- Compatibility of the bounded-below model with the unbounded right adjoint. -/
  compatibility :
    plus ⋙ DerivedCategory.Plus.CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
        right ⋙ inclusion X

/-- The compatibility of a bounded-below right-adjoint model before forgetting
quasicoherence. -/
noncomputable def PlusRightAdjoint.restrictionIso
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A : PlusRightAdjoint f) :
    A.plus ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙ A.right :=
  ((ObjectProperty.fullyFaithfulι
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))).whiskeringRight
        (Plus Y)).preimageIso A.compatibility

/-- Lift a natural transformation between unbounded right-adjoint models to their specified
bounded-below restrictions. -/
noncomputable def PlusRightAdjoint.map
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) (alpha : A.right ⟶ B.right) : A.plus ⟶ B.plus :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight (Plus Y)).preimage
    (A.compatibility.hom ≫
      Functor.whiskerLeft
        (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))
        (Functor.whiskerRight alpha (inclusion X)) ≫
      B.compatibility.inv)

/-- Lifting the identity transformation preserves the identity of the specified model. -/
@[simp]
theorem PlusRightAdjoint.map_id
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A : PlusRightAdjoint f) : A.map A (𝟙 A.right) = 𝟙 A.plus := by
  simp [PlusRightAdjoint.map]

/-- Lift a specified unbounded isomorphism by transporting both of its maps
through the ambient compatibility isomorphisms. The inverse is supplied by `e.inv`,
rather than selected from an invertibility assertion about the lifted map. -/
noncomputable def PlusRightAdjoint.mapIso
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) (e : A.right ≅ B.right) : A.plus ≅ B.plus :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight (Plus Y)).preimageIso
    (A.compatibility ≪≫
      Functor.isoWhiskerLeft
        (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))
        (Functor.isoWhiskerRight e (inclusion X)) ≪≫
      B.compatibility.symm)

/-- The forward map of the lifted isomorphism is the lift of its forward map. -/
@[simp]
theorem PlusRightAdjoint.mapIso_hom
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) (e : A.right ≅ B.right) :
    (A.mapIso B e).hom = A.map B e.hom := rfl

/-- The inverse map is the lift of the specified inverse, with the models exchanged. -/
@[simp]
theorem PlusRightAdjoint.mapIso_inv
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) (e : A.right ≅ B.right) :
    (A.mapIso B e).inv = B.map A e.inv := by
  simp [PlusRightAdjoint.mapIso, PlusRightAdjoint.map, Category.assoc]

/-- An invertible unbounded comparison lifts to an invertible comparison of the specified
bounded-below right-adjoint models. -/
theorem PlusRightAdjoint.map_isIso
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) (alpha : A.right ⟶ B.right) [IsIso alpha] :
    IsIso (A.map B alpha) :=
  (A.mapIso B (asIso alpha)).isIso_hom

/-- The canonical isomorphism between two bounded-below models of right adjoints to the same
derived pushforward functor. -/
noncomputable def PlusRightAdjoint.iso
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) : A.plus ≅ B.plus :=
  A.mapIso B (A.adjunction.rightAdjointUniq B.adjunction)

/-- The canonical right-adjoint model comparison has the specified lifted forward map. -/
@[simp]
theorem PlusRightAdjoint.iso_hom
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) :
    (A.iso B).hom = A.map B (A.adjunction.rightAdjointUniq B.adjunction).hom := rfl

/-- Its inverse is the lift of the inverse supplied by adjunction uniqueness. -/
@[simp]
theorem PlusRightAdjoint.iso_inv
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A B : PlusRightAdjoint f) :
    (A.iso B).inv = B.map A (A.adjunction.rightAdjointUniq B.adjunction).inv :=
  A.mapIso_inv B (A.adjunction.rightAdjointUniq B.adjunction)

/-- The canonical comparison of a specified model with itself is the identity. -/
@[simp]
theorem PlusRightAdjoint.iso_refl
    {X Y : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A : PlusRightAdjoint f) : A.iso A = Iso.refl A.plus := by
  apply Iso.ext
  simp

/-- The canonical compatibility of a composite bounded-below model with the composite
unbounded right adjoint. -/
noncomputable def PlusRightAdjoint.compRestrictionIso
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (A : PlusRightAdjoint f) (B : PlusRightAdjoint g) :
    (B.plus ⋙ A.plus) ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Z.toRingedSpace) ⋙
        (B.right ⋙ A.right) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft B.plus A.restrictionIso ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight B.restrictionIso A.right ≪≫
    Functor.associator _ _ _

/-- The composite bounded-below model agrees with the composite unbounded right adjoint
after passage to the ambient derived category. -/
noncomputable def PlusRightAdjoint.compCompatibility
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (A : PlusRightAdjoint f) (B : PlusRightAdjoint g) :
    (B.plus ⋙ A.plus) ⋙ DerivedCategory.Plus.CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Z.toRingedSpace) ⋙
        (B.right ⋙ A.right) ⋙ inclusion X :=
  Functor.isoWhiskerRight (A.compRestrictionIso B) (inclusion X)

/-- Compose two bounded-below right-adjoint models using the canonical composition
adjunction and compatibility comparison. -/
noncomputable def PlusRightAdjoint.comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    [QuasiCompact (f ≫ g)] [QuasiSeparated (f ≫ g)]
    (A : PlusRightAdjoint f) (B : PlusRightAdjoint g) : PlusRightAdjoint (f ≫ g) where
  right := B.right ⋙ A.right
  adjunction := compositeRightAdjunction f g
    (RingedSpace.modulePullbackDerived.compComparison_isIso f.toShHom g.toShHom)
    A.right B.right A.adjunction B.adjunction
  plus := B.plus ⋙ A.plus
  compatibility := A.compCompatibility B

namespace pushforwardCohomologyIn

/-- Equal scheme morphisms induce the same derived QCoh pushforward, with all relative
quasi-compactness and quasi-separatedness assumptions retained. -/
def congrIso {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (h : f = g) : pushforwardCohomologyIn f ≅ pushforwardCohomologyIn g := by
  subst g
  exact Iso.refl _

end pushforwardCohomologyIn

namespace OpenImmersion

/-- The canonical comparison from exact derived pullback along an open immersion to the
chosen total derived pullback. -/
noncomputable def exactPullbackComparison {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    (AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.exactPullback j).mapDerivedCategory ⟶
      RingedSpace.modulePullbackDerived j.toShHom :=
  ExactFunctor.LeftDerived.comparison
    (AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.exactPullback j)
    (RingedSpace.modulePullbackDerived j.toShHom)
    ((RingedSpace.modulePullbackToDerived j.toShHom).totalLeftDerivedCounit
      DerivedCategory.Qh (RingedSpace.ModuleQis X.toRingedSpace))
    (inferInstanceAs
      (((RingedSpace.modulePullbackToDerived j.toShHom).totalLeftDerived
          DerivedCategory.Qh (RingedSpace.ModuleQis X.toRingedSpace)).IsLeftDerivedFunctor
        ((RingedSpace.modulePullbackToDerived j.toShHom).totalLeftDerivedCounit
          DerivedCategory.Qh (RingedSpace.ModuleQis X.toRingedSpace))
        (RingedSpace.ModuleQis X.toRingedSpace)))

/-- Exact derived pullback and total derived pullback agree along an open immersion. -/
theorem exactPullbackComparison_isIso {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] : IsIso (exactPullbackComparison j) := by
  let E := AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.exactPullback j
  let LF := RingedSpace.modulePullbackDerived j.toShHom
  let ε := (RingedSpace.modulePullbackToDerived j.toShHom).totalLeftDerivedCounit
    DerivedCategory.Qh (RingedSpace.ModuleQis X.toRingedSpace)
  letI : LF.IsLeftDerivedFunctor ε (RingedSpace.ModuleQis X.toRingedSpace) :=
    inferInstanceAs
      (((RingedSpace.modulePullbackToDerived j.toShHom).totalLeftDerived
        DerivedCategory.Qh (RingedSpace.ModuleQis X.toRingedSpace)).IsLeftDerivedFunctor
        ε (RingedSpace.ModuleQis X.toRingedSpace))
  let hE : E.mapDerivedCategory.IsLeftDerivedFunctor
      E.obj.mapDerivedCategoryFactorsh.hom (RingedSpace.ModuleQis X.toRingedSpace) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (RingedSpace.ModuleQis X.toRingedSpace) E.mapDerivedCategory
      E.obj.mapDerivedCategoryFactorsh
  exact (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    LF ε (RingedSpace.ModuleQis X.toRingedSpace) E.mapDerivedCategory
    E.obj.mapDerivedCategoryFactorsh.hom).mp hE

/-- The canonical isomorphism from exact derived pullback along an open immersion to total
derived pullback. -/
noncomputable def exactPullbackIso {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    (AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.exactPullback j).mapDerivedCategory ≅
      RingedSpace.modulePullbackDerived j.toShHom :=
  @asIso _ _ _ _ (exactPullbackComparison j) (exactPullbackComparison_isIso j)

/-- Bounded-below pullback along an open immersion agrees with unbounded derived
pullback after forgetting the boundedness condition. -/
noncomputable def pullbackPlusAmbientIso {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    pullbackPlus j ⋙ DerivedCategory.Plus.CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        DerivedQCoh.pullback j ⋙ inclusion U :=
  let E := AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.exactPullback j
  let leftComparison :
      pullbackPlus j ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
        DerivedCategory.Plus.CohomologyIn.ambient
            (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
          RingedSpace.modulePullbackDerived j.toShHom :=
    Functor.isoWhiskerRight
        (ObjectProperty.FullSubcategory.restrict.compιIso
          (ExactFunctor.Derived.Plus.functor E) (pullbackPlusMapsTo j))
        DerivedCategory.Plus.ι ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ExactFunctor.Derived.Plus.compιIso E) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerLeft _ (exactPullbackIso j)
  let rightComparison :
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
          DerivedQCoh.pullback j) ⋙ inclusion U ≅
        DerivedCategory.Plus.CohomologyIn.ambient
            (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
          RingedSpace.modulePullbackDerived j.toShHom :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedQCoh.pullback.inclusionIso j) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (DerivedCategory.Plus.CohomologyIn.toUnbounded.compιIso
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
        (RingedSpace.modulePullbackDerived j.toShHom)
  leftComparison ≪≫ rightComparison.symm

/-- Bounded-below pullback agrees with unbounded pullback before forgetting
quasicoherence. -/
noncomputable def pullbackPlusRestrictionIso {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    pullbackPlus j ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        DerivedQCoh.pullback j :=
  ((ObjectProperty.fullyFaithfulι
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace))).whiskeringRight
        (Plus X)).preimageIso (pullbackPlusAmbientIso j)

section Clopen

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The target augmentation used by native derived composition is a quasi-isomorphism
when the first morphism is open: its direct image preserves K-injectives. -/
theorem pushforwardCompAugmentation_quasiIso {X Y Z : Scheme.{u}}
    (j : X ⟶ Y) (p : Y ⟶ Z) [IsOpenImmersion j]
    (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    QuasiIso (Functor.KInjectiveModel.compositionAugmentation.{u, u}
      (RingedSpace.Hom.pushforward j.toShHom) (RingedSpace.Hom.pushforward p.toShHom) K) := by
  let A := X.toRingedSpace.Modules
  let B := Y.toRingedSpace.Modules
  let F := RingedSpace.Hom.pushforward j.toShHom
  let G := RingedSpace.Hom.pushforward p.toShHom
  let I : CochainComplex A ℤ := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} A).obj K
  let J : CochainComplex B ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let s : J ⟶ (CochainComplex.KInjectiveResolution.Construction.replacement.{u} B).obj J :=
    (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} B).app J
  letI : CochainComplex.IsKInjective I :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A K
  letI : CochainComplex.IsKInjective J := pushforward_isKInjective j I
  letI : CochainComplex.IsKInjective ((CochainComplex.KInjectiveResolution.Construction.replacement.{u} B).obj J) :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective B J
  letI : QuasiIso s :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso B J
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff s).mp inferInstance
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨G.mapHomotopyEquiv e, congrArg (G.mapHomologicalComplex _).map he⟩

/-- Native K-injective composition of pushforwards with an open first morphism.
Its inverse uses only the proved augmentation quasi-isomorphism. -/
def ambientPushforwardCompIso {X Y Z : Scheme.{u}}
    (j : X ⟶ Y) (p : Y ⟶ Z) [IsOpenImmersion j] :
    RingedSpace.moduleDerivedPushforward j.toShHom ⋙
        RingedSpace.moduleDerivedPushforward p.toShHom ≅
      RingedSpace.moduleDerivedPushforward (j ≫ p).toShHom := by
  let F := RingedSpace.Hom.pushforward j.toShHom
  let G := RingedSpace.Hom.pushforward p.toShHom
  let H := RingedSpace.Hom.pushforward (j ≫ p).toShHom
  let eF : Functor.KInjectiveModel.derived.{u} F ≅
      RingedSpace.moduleDerivedPushforward j.toShHom :=
    Functor.KInjectiveModel.Homotopy.isoOfModel F _ (Functor.RightDerived.Homotopy.unit F)
  let eG : Functor.KInjectiveModel.derived.{u} G ≅
      RingedSpace.moduleDerivedPushforward p.toShHom :=
    Functor.KInjectiveModel.Homotopy.isoOfModel G _ (Functor.RightDerived.Homotopy.unit G)
  let eH : Functor.KInjectiveModel.derived.{u} H ≅
      RingedSpace.moduleDerivedPushforward (j ≫ p).toShHom :=
    Functor.KInjectiveModel.Homotopy.isoOfModel H _ (Functor.RightDerived.Homotopy.unit H)
  exact Functor.isoWhiskerRight eF.symm (RingedSpace.moduleDerivedPushforward p.toShHom) ≪≫
    Functor.isoWhiskerLeft (Functor.KInjectiveModel.derived.{u} F) eG.symm ≪≫
    (Functor.KInjectiveModel.compositionIso.{u, u} F G
      (pushforwardCompAugmentation_quasiIso j p)).symm ≪≫
    Functor.KInjectiveModel.mapIso (F ⋙ G)
      (RingedSpace.Hom.pushforwardCompIso j.toShHom p.toShHom).symm ≪≫ eH

/-- Restrict the actual clopen derived adjunction to quasicoherent cohomology. -/
def pushforwardPullbackAdjunction {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (hU : IsClosed (j.opensRange : Set X)) :
    DerivedQCoh.pushforwardCohomologyIn j ⊣ OpenImmersion.pullback j :=
  ObjectProperty.FullSubcategory.adjunction
    (RingedSpace.moduleDerivedPushforward j.toShHom) (exactPullback j).mapDerivedCategory
    (moduleDerivedPushforwardPullbackAdjunction j hU)
    (DerivedQCoh.pushforwardCohomologyIn.mapsTo j) (pullbackMapsTo j)

/-- Exact open pullback commutes with passage from bounded-below to unbounded QCoh
complexes, using the same exact-functor producer in both degrees. -/
def exactPullbackPlusRestrictionIso {X U : Scheme.{u}}
    (j : U ⟶ X) [IsOpenImmersion j] :
    pullbackPlus j ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙
        OpenImmersion.pullback j :=
  ((ObjectProperty.fullyFaithfulι (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace))).whiskeringRight
      (Plus X)).preimageIso
    (Functor.isoWhiskerLeft
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)).ι
      (ExactFunctor.Derived.Plus.compιIso (exactPullback j)))

/-- Lift native open-first pushforward composition through the fully faithful QCoh inclusion. -/
def pushforwardCompIso {X Y Z : Scheme.{u}}
    (j : X ⟶ Y) (p : Y ⟶ Z) [IsOpenImmersion j] [QuasiCompact j]
    [QuasiCompact p] [QuasiSeparated p] :
    DerivedQCoh.pushforwardCohomologyIn j ⋙ DerivedQCoh.pushforwardCohomologyIn p ≅
      DerivedQCoh.pushforwardCohomologyIn (j ≫ p) :=
  ((ObjectProperty.fullyFaithfulι (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty Z.toRingedSpace))).whiskeringRight
      (DerivedQCoh X)).preimageIso
    (Functor.isoWhiskerLeft (DerivedQCoh.inclusion X)
      (ambientPushforwardCompIso j p))

end Clopen

end OpenImmersion

/-- Restricting a bounded-below right-adjoint model along an open immersion agrees with
first forgetting boundedness and then applying the two unbounded functors. -/
noncomputable def PlusRightAdjoint.openRestrictionAmbientIso
    {X Y U : Scheme.{u}} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    (A : PlusRightAdjoint f) (j : U ⟶ X) [IsOpenImmersion j] :
    (A.plus ⋙ OpenImmersion.pullbackPlus j) ⋙ DerivedCategory.Plus.CohomologyIn.ambient
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙ A.right) ⋙
        (DerivedQCoh.pullback j ⋙ inclusion U) :=
  let restrictionComparison :
      (A.plus ⋙ OpenImmersion.pullbackPlus j) ⋙
          DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace) ≅
        (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙ A.right) ⋙
          DerivedQCoh.pullback j :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft A.plus (OpenImmersion.pullbackPlusRestrictionIso j) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight A.restrictionIso (DerivedQCoh.pullback j) ≪≫
      Functor.associator _ _ _
  Functor.isoWhiskerRight restrictionComparison (inclusion U)

/-- Lift an isomorphism detected after forgetting bounded-below quasicoherent objects to
the bounded-below category. -/
noncomputable def Plus.isoOfAmbientIso {X Y : Scheme.{u}}
    (F G : Plus X ⥤ Plus Y)
    (e : F ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ≅
        G ⋙ DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)) : F ≅ G :=
  (((ObjectProperty.fullyFaithfulι
      (DerivedCategory.Plus.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))).comp
      DerivedCategory.TStructure.t.plus.fullyFaithfulι).whiskeringRight
        (Plus X)).preimageIso e

/-- The canonical dual base-change isomorphism for a cartesian square whose horizontal
base-change morphism is flat. -/
noncomputable def PlusRightAdjoint.dualBaseChangeIso
    {X' X Y' Y : Scheme.{u}}
    [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) [Flat g]
    (sq : IsPullback g' f' f g) (A : PlusRightAdjoint f) (A' : PlusRightAdjoint f') :
    A'.right ⋙ pushforwardCohomologyIn g' ≅ pushforwardCohomologyIn g ⋙ A.right :=
  @asIso _ _ _ _
    (BaseChange.rightMate g' f' f g sq.toCommSq A.right A'.right
      A.adjunction A'.adjunction)
    (BaseChange.rightMate_isIso_of_flat g' f' f g sq A.right A'.right
      A.adjunction A'.adjunction)

/-- The exceptional base-change map for a cartesian square with proper vertical maps and
flat open horizontal maps over a Noetherian base is invertible on bounded-below objects. -/
theorem PlusRightAdjoint.openBaseChangeApp_isIso
    {X' X Y' Y : Scheme.{u}}
    [IsNoetherian Y]
    [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [IsProper f] [IsProper f'] [IsOpenImmersion g] [IsOpenImmersion g']
    (sq : IsPullback g' f' f g) (A : PlusRightAdjoint f) (A' : PlusRightAdjoint f')
    (K : Plus Y) :
    IsIso (rightAdjointBaseChangeMap g' g A.right A'.right
      (A.dualBaseChangeIso g' f' f g sq A')
      ((DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj K)) := sorry

/-- Naturality of the bounded-below exceptional base-change components. -/
theorem PlusRightAdjoint.openBaseChange_naturality
    {X' X Y' Y : Scheme.{u}}
    [IsNoetherian Y]
    [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [IsProper f] [IsProper f'] [IsOpenImmersion g] [IsOpenImmersion g']
    (sq : IsPullback g' f' f g) (A : PlusRightAdjoint f) (A' : PlusRightAdjoint f')
    {K L : Plus Y} (φ : K ⟶ L) :
    ((DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
        (A.right ⋙ pullback g')).map φ) ≫
        rightAdjointBaseChangeMap g' g A.right A'.right
          (A.dualBaseChangeIso g' f' f g sq A')
          ((DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj L) =
      rightAdjointBaseChangeMap g' g A.right A'.right
          (A.dualBaseChangeIso g' f' f g sq A')
          ((DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj K) ≫
        ((DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
          (pullback g ⋙ A'.right)).map φ) :=
  (CategoryTheory.DerivedBaseChange.mapOfRight
    (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction g')
    (A.dualBaseChangeIso g' f' f g sq A').inv).naturality
      ((DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).map φ)

/-- The canonical exceptional base-change isomorphism on bounded-below objects. -/
noncomputable def PlusRightAdjoint.openBaseChangeIso
    {X' X Y' Y : Scheme.{u}}
    [IsNoetherian Y]
    [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y'] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
    (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    [IsProper f] [IsProper f'] [IsOpenImmersion g] [IsOpenImmersion g']
    (sq : IsPullback g' f' f g) (A : PlusRightAdjoint f) (A' : PlusRightAdjoint f') :
    DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
        (A.right ⋙ pullback g') ≅
      DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) ⋙
        (pullback g ⋙ A'.right) :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _
      (rightAdjointBaseChangeMap g' g A.right A'.right
        (A.dualBaseChangeIso g' f' f g sq A')
        ((DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj K))
      (A.openBaseChangeApp_isIso g' f' f g sq A' K))
    (fun φ ↦ A.openBaseChange_naturality g' f' f g sq A' φ)

namespace PlusRightAdjoint

section Interior

variable {X Y U : Scheme.{u}}
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [CompactSpace U] [QuasiSeparatedSpace U]
variable (f : X ⟶ Y) (j : U ⟶ Y) (j' : U ⟶ X)
variable [IsOpenImmersion j] [IsOpenImmersion j'] (fac : j' ≫ f = j)

/-- The existing canonical base-change map for the common-interior square,
with identity pushforward eliminated by its canonical comparison. -/
noncomputable def interiorRestriction :
    pushforwardCohomologyIn f ⋙ pullback j ⟶ pullback j' :=
  BaseChange.map j' (𝟙 U) f j ⟨by simpa using fac⟩ ≫
    Functor.whiskerLeft (pullback j') (pushforwardIdentityIso U).hom ≫
    (Functor.rightUnitor _).hom

/-- The fixed dual base-change map `ξ : Rj'_* → c Rj_*`.
It uses the existing `BaseChange.rightMate`, with the actual identity-pushforward
adjunction eliminating the right adjoint of the identity on the interior. -/
noncomputable def interiorDualBaseChange (C : PlusRightAdjoint f) :
    pushforwardCohomologyIn j' ⟶ pushforwardCohomologyIn j ⋙ C.right :=
  (Functor.leftUnitor _).inv ≫
    BaseChange.rightMate j' (𝟙 U) f j ⟨by simpa using fac⟩ C.right (𝟭 _)
      C.adjunction (Adjunction.id.ofNatIsoLeft (pushforwardIdentityIso U).symm)

/-- The interior-preimage condition makes the common-interior square cartesian.
Invertibility transfers from the existing named flat-base-change mate theorem;
there is no new existence or invertibility assumption choosing data here. -/
theorem interiorDualBaseChange_isIso (C : PlusRightAdjoint f)
    (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange) :
    IsIso (interiorDualBaseChange f j j' fac C) := by
  let sq : IsPullback j' (𝟙 U) f j :=
    (IsOpenImmersion.isPullback (𝟙 U) j' j f (by simpa using fac) hpre).flip
  letI := BaseChange.rightMate_isIso_of_flat j' (𝟙 U) f j sq C.right (𝟭 _)
    C.adjunction (Adjunction.id.ofNatIsoLeft (pushforwardIdentityIso U).symm)
  unfold interiorDualBaseChange
  infer_instance

/-- The actual exceptional comparison `j'^* c → j^*` of Stacks 0AA0.
It is the inverse mate of the fixed dual base-change map: its components are
`j'^* c(unit_j)`, followed by `j'^*(ξ⁻¹)`, followed by `counit_j'`.
No ordinary restriction or trace transformation is substituted for this map. -/
noncomputable def interiorExceptional (C : PlusRightAdjoint f)
    (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange) :
    C.right ⋙ pullback j' ⟶ pullback j :=
  let ξ := @asIso _ _ _ _ (interiorDualBaseChange f j j' fac C)
    (interiorDualBaseChange_isIso f j j' fac C hpre)
  DerivedBaseChange.mapOfRight
      (pullbackPushforwardAdjunction j) (pullbackPushforwardAdjunction j')
      (ξ.inv ≫ (Functor.leftUnitor (pushforwardCohomologyIn j')).inv) ≫
    (Functor.rightUnitor (pullback j)).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The unit / inverse dual base-change / counit formula for every exceptional
component. It exposes the actual data used by `interiorExceptional`. -/
theorem interiorExceptional_app (C : PlusRightAdjoint f)
    (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange) (K : DerivedQCoh Y) :
    (interiorExceptional f j j' fac C hpre).app K =
      (pullback j').map (C.right.map ((pullbackPushforwardAdjunction j).unit.app K)) ≫
        (pullback j').map
          ((@asIso _ _ _ _ (interiorDualBaseChange f j j' fac C)
            (interiorDualBaseChange_isIso f j j' fac C hpre)).inv.app
              ((pullback j).obj K)) ≫
        (pullbackPushforwardAdjunction j').counit.app ((pullback j).obj K) := by
  simp [interiorExceptional, DerivedBaseChange.mapOfRight, mateEquiv, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Properness is needed for exceptional invertibility, and boundedness is retained
by evaluating on `Plus Y`. This is the identity-interior specialization of
`openBaseChangeApp_isIso`, with the actual identity-pushforward adjunction.
The underlying natural transformation is unbounded. -/
theorem interiorExceptional_app_isIso [IsNoetherian Y] [IsProper f]
    (C : PlusRightAdjoint f) (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange)
    (K : Plus Y) :
    IsIso ((interiorExceptional f j j' fac C hpre).app
      ((DerivedCategory.Plus.CohomologyIn.toUnbounded
        (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj K)) := by
  let I : PlusRightAdjoint (𝟙 U) :=
    { right := 𝟭 _
      adjunction := Adjunction.id.ofNatIsoLeft (pushforwardIdentityIso U).symm
      plus := 𝟭 _
      compatibility :=
        Functor.leftUnitor _ ≪≫
          (DerivedCategory.Plus.CohomologyIn.toUnbounded.compιIso
            (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).symm ≪≫
          Functor.isoWhiskerLeft _ (Functor.leftUnitor _).symm }
  let sq : IsPullback j' (𝟙 U) f j :=
    (IsOpenImmersion.isPullback (𝟙 U) j' j f (by simpa using fac) hpre).flip
  have h := C.openBaseChangeApp_isIso j' (𝟙 U) f j sq I K
  simpa [interiorExceptional, interiorDualBaseChange, rightAdjointBaseChangeMap,
    dualBaseChangeIso, I, DerivedBaseChange.mapOfRight, mateEquiv, Category.assoc] using h

omit [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  [CompactSpace U] [QuasiSeparatedSpace U] in
/-- The interior-preimage condition persists on every further open sub-interior. -/
theorem interior_preimage_comp (fac : j' ≫ f = j)
    (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange)
    {W : Scheme.{u}} (i : W ⟶ U) [IsOpenImmersion i] :
    f ⁻¹ᵁ (i ≫ j).opensRange = (i ≫ j').opensRange := by
  ext x
  change f x ∈ (i ≫ j).opensRange ↔ x ∈ (i ≫ j').opensRange
  simp only [Scheme.Hom.mem_opensRange, Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨w, hw⟩
    have hx : f x ∈ j.opensRange := ⟨i w, hw⟩
    have hx' : x ∈ j'.opensRange := by
      change x ∈ f ⁻¹ᵁ j.opensRange at hx
      rw [hpre] at hx
      exact hx
    obtain ⟨v, hv⟩ := hx'
    have hf : f (j' v) = j v := congrArg (fun k : U ⟶ Y ↦ k v) fac
    have hvw : i w = v := j.isOpenEmbedding.injective (hw.trans (hv ▸ hf))
    exact ⟨w, by rw [hvw, hv]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hf : f (j' (i w)) = j (i w) := congrArg (fun k : U ⟶ Y ↦ k (i w)) fac
    exact hf.symm.trans (congrArg f hw)

/-- Compatibility with every further quasi-compact open immersion of the common
interior. Both sides use the independently constructed exceptional comparison;
the composition isomorphisms identify iterated pullback with restriction to the
smaller interior. Properness is not needed for this mate identity. -/
theorem interiorExceptional_restrict (C : PlusRightAdjoint f)
    (hpre : f ⁻¹ᵁ j.opensRange = j'.opensRange)
    {W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    (i : W ⟶ U) [IsOpenImmersion i] :
    Functor.whiskerRight (interiorExceptional f j j' fac C hpre) (pullback i) ≫
        (pullbackCompIso i j
          (RingedSpace.modulePullbackDerived.compComparison_isIso i.toShHom j.toShHom)).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft C.right
          (pullbackCompIso i j'
            (RingedSpace.modulePullbackDerived.compComparison_isIso
              i.toShHom j'.toShHom)).hom ≫
        interiorExceptional f (i ≫ j) (i ≫ j')
          (by rw [Category.assoc, fac]) C (interior_preimage_comp f j j' fac hpre i) := sorry

end Interior

end PlusRightAdjoint

end AlgebraicGeometry.Scheme.DerivedQCoh
