module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u v

@[expose] public section

noncomputable section

attribute [local instance] HasSheafify.isRightAdjoint

namespace AlgebraicGeometry.Scheme

/-- Global sections of an étale sheaf of sets at the identity étale object. -/
abbrev etaleGlobalSections {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (Type v)) : Type v :=
  F.obj.obj (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance))

/-- Sections of an inverse-image étale sheaf at the base change of the identity object. -/
abbrev etalePullbackIdentitySections {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type v)) : Type v :=
  ((Sheaf.smallEtaleInverseImage f (Type v)).obj G).obj.obj
    (op ((smallEtalePullback f).obj (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)))

/-- Pullback of global sections of an étale sheaf of sets along a scheme morphism,
valued at the base change of the identity étale object. -/
def etaleSectionsPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [HasWeakSheafify Y.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type v)) :
    etaleGlobalSections G →
      (((smallEtalePullback f).sheafPullback (Type v)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).obj.obj
        (op ((smallEtalePullback f).obj
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) :=
  fun s ↦
    ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso (Type v)
        (((smallEtalePullback f).sheafPullback (Type v)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G)
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom
      ((((smallEtalePullback f).sheafAdjunctionContinuous
            (Type v) Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
        (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) s)

/-- The sections-pullback map is the adjunction-unit component at the identity étale object. -/
theorem etaleSectionsPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [HasWeakSheafify Y.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type v))
    (s : etaleGlobalSections G) :
    etaleSectionsPullback f G s =
      ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso (Type v)
          (((smallEtalePullback f).sheafPullback (Type v)
              Y.smallEtaleTopology X.smallEtaleTopology).obj G)
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom
        ((((smallEtalePullback f).sheafAdjunctionContinuous
              (Type v) Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
          (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) s) := sorry
/-- Pullback of abelian global sections along a scheme morphism, as the adjunction-unit
component at the identity étale object. -/
def etaleAbelianSectionsPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ((sheafToPresheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj G).obj
        (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) ⟶
      (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).obj.obj
        (op ((smallEtalePullback f).obj
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) :=
  ((((smallEtalePullback f).sheafAdjunctionContinuous
          AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
      (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) ≫
    ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso AddCommGrpCat.{u}
        (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).obj G)
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom

/-- The abelian sections-pullback is the adjunction-unit component at the identity
étale object, transported by the continuous pushforward evaluation iso. -/
theorem etaleAbelianSectionsPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleAbelianSectionsPullback f G =
      ((((smallEtalePullback f).sheafAdjunctionContinuous
            AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
        (op (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))) ≫
        ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso AddCommGrpCat.{u}
            (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
                Y.smallEtaleTopology X.smallEtaleTopology).obj G)
            (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom := sorry

/-- Reassociation identifying sections after the adjunction unit with
`pushforward ⋙ sections` evaluated on the inverse image. -/
theorem etaleAbelianSectionsPullback_unit_assoc {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (siteAbelianSectionsFunctor Y.smallEtaleTopology
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).obj
        (((smallEtalePullback f).sheafPullback AddCommGrpCat.{u}
              Y.smallEtaleTopology X.smallEtaleTopology ⋙
            (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
              Y.smallEtaleTopology X.smallEtaleTopology).obj G) =
      (((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
            Y.smallEtaleTopology X.smallEtaleTopology ⋙
          siteAbelianSectionsFunctor Y.smallEtaleTopology
            (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).obj
        ((Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u}).obj G)) := sorry

/-- Reassociation identifying sections of the inverse image with the composite
`inverse image ⋙ sections`. -/
theorem etaleAbelianSectionsPullback_target_assoc {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (siteAbelianSectionsFunctor X.smallEtaleTopology
          ((smallEtalePullback f).obj
            (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))).obj
        ((Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u}).obj G) =
      (Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u} ⋙
          siteAbelianSectionsFunctor X.smallEtaleTopology
            ((smallEtalePullback f).obj
              (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))).obj G := sorry

/-- The adjunction-unit construction of abelian sections pullback is natural in the sheaf. -/
theorem etaleAbelianSectionsPullbackNatTrans_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    let sourceSections := siteAbelianSectionsFunctor Y.smallEtaleTopology
      (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)
    let targetSections := Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u} ⋙
      siteAbelianSectionsFunctor X.smallEtaleTopology
        ((smallEtalePullback f).obj (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance))
    let pullbackMap (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :=
      sourceSections.map (((smallEtalePullback f).sheafAdjunctionContinuous
        AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).unit.app G) ≫
      eqToHom (etaleAbelianSectionsPullback_unit_assoc f G) ≫
      (SiteAbelianSectionsDerived.sectionsIso
        (JC := Y.smallEtaleTopology) (JD := X.smallEtaleTopology) (smallEtalePullback f)
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom.app
          ((Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u}).obj G) ≫
      eqToHom (etaleAbelianSectionsPullback_target_assoc f G)
    ∀ (G H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (morphism : G ⟶ H),
      sourceSections.map morphism ≫ pullbackMap H =
        pullbackMap G ≫ targetSections.map morphism := sorry

/-- Underived natural transformation realizing pullback of abelian global sections
along a scheme morphism, as the adjunction unit followed by `sectionsIso`. -/
def etaleAbelianSectionsPullbackNatTrans {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    siteAbelianSectionsFunctor Y.smallEtaleTopology
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance) ⟶
      Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u} ⋙
        siteAbelianSectionsFunctor X.smallEtaleTopology
          ((smallEtalePullback f).obj
            (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)) where
  app G :=
    (siteAbelianSectionsFunctor Y.smallEtaleTopology
        (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).map
      (((smallEtalePullback f).sheafAdjunctionContinuous
          AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology).unit.app G) ≫
      eqToHom (etaleAbelianSectionsPullback_unit_assoc f G) ≫
      (SiteAbelianSectionsDerived.sectionsIso
          (JC := Y.smallEtaleTopology) (JD := X.smallEtaleTopology)
          (smallEtalePullback f)
          (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance)).hom.app
        ((Sheaf.smallEtaleInverseImage f AddCommGrpCat.{u}).obj G) ≫
      eqToHom (etaleAbelianSectionsPullback_target_assoc f G)
  naturality G H morphism := etaleAbelianSectionsPullbackNatTrans_naturality f G H morphism


/-! ## Local sections and the geometric stalk comparison

The forward stalk map below is specified by unit germs. Only its unique inverse
is obtained with `asIso`; no local representative is selected as data.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The composite geometric point, with exactly the same algebraically closed field. -/
def etalePullbackGeometricPoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) : GeometricPoint Y where
  toFieldValuedPoint := @FieldValuedPoint.of Y x.K x.field (x.hom ≫ f)
  isAlgClosed := x.isAlgClosed

/-- Composing geometric points along two morphisms agrees with the composite,
without changing the field or its algebraic closedness witness. -/
theorem etalePullbackGeometricPoint_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ X) (z : GeometricPoint Z) :
    etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z) =
      etalePullbackGeometricPoint (g ≫ f) z := by
  exact congrArg (fun h : Spec (.of z.K) ⟶ Y ↦
    ({ toFieldValuedPoint := @FieldValuedPoint.of Y z.K z.field h
       isAlgClosed := z.isAlgClosed } : GeometricPoint Y)) (Category.assoc z.hom g f)

/-- Base change of a lift of the composite point, given by the pullback universal property. -/
def etalePullbackPointLift {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) (U : Y.Etale)
    (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U) :
    x.toSmallEtalePoint.fiber.obj ((smallEtalePullback f).obj U) :=
  Over.homMk (pullback.lift a.left x.hom a.w) (by
    change pullback.lift a.left x.hom a.w ≫ pullback.snd U.hom f = x.hom
    exact pullback.lift_snd _ _ _)

/-- Projection of a base-changed lift to its source neighborhood. -/
def etalePullbackPointLiftProject {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) (U : Y.Etale)
    (a : x.toSmallEtalePoint.fiber.obj ((smallEtalePullback f).obj U)) :
    (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U :=
  Over.homMk (a.left ≫ pullback.fst U.hom f) (by
    change (a.left ≫ pullback.fst U.hom f) ≫ U.hom = x.hom ≫ f
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ f) a.w)

/-- A pointed base change is exactly a lift of the composite geometric point.
This is the objectwise identification of the comapped fiber functor. -/
def etalePullbackPointLiftEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) (U : Y.Etale) :
    x.toSmallEtalePoint.fiber.obj ((smallEtalePullback f).obj U) ≃
      (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U where
  toFun := etalePullbackPointLiftProject f x U
  invFun := etalePullbackPointLift f x U
  left_inv a := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [etalePullbackPointLift, etalePullbackPointLiftProject]
    · change pullback.lift (a.left ≫ pullback.fst U.hom f) x.hom _ ≫
        pullback.snd U.hom f = a.left ≫ pullback.snd U.hom f
      rw [pullback.lift_snd]
      exact a.w.symm
  right_inv a := by
    apply Over.OverMorphism.ext
    simp [etalePullbackPointLift, etalePullbackPointLiftProject]

/-- The lift identification respects morphisms of source étale neighborhoods. -/
theorem etalePullbackPointLift_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) {U V : Y.Etale} (i : U ⟶ V)
    (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U) :
    x.toSmallEtalePoint.fiber.map ((smallEtalePullback f).map i)
        (etalePullbackPointLift f x U a) =
      etalePullbackPointLift f x V
        ((etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.map i a) := by
  apply Over.OverMorphism.ext
  change (pullback.lift a.left x.hom a.w ≫
    pullback.lift (pullback.fst U.hom f ≫ i.left) (pullback.snd U.hom f) _) =
      pullback.lift (a.left ≫ i.left) x.hom _
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- Identification of the comapped fiber functor with the composite geometric point.
The inverse components are the explicit pullback lifts above. -/
def etalePullbackPointFiberIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) :
    smallEtalePullback f ⋙ x.toSmallEtalePoint.fiber ≅
      (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber :=
  (NatIso.ofComponents (fun U ↦ (etalePullbackPointLiftEquiv f x U).symm.toIso)
    (by
      intro U V i
      ext a
      exact (etalePullbackPointLift_naturality f x i a).symm)).symm

/-- Pushing forward the skyscraper at `x` gives the skyscraper at `f(x)`.
The isomorphism is induced by the explicit equivalence of pointed étale lifts:
on each étale object it reindexes the product by `etalePullbackPointLift`.
In particular, it does not use an inverse-image stalk comparison. -/
def etalePullbackSkyscraperIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : GeometricPoint X) (M : Type (max u v)) :
    ((smallEtalePullback f).sheafPushforwardContinuous (Type (max u v))
      Y.smallEtaleTopology X.smallEtaleTopology).obj (x.toSmallEtalePoint.skyscraperSheaf M) ≅
    (etalePullbackGeometricPoint f x).toSmallEtalePoint.skyscraperSheaf M :=
  ObjectProperty.isoMk _
    (Functor.isoWhiskerRight (NatIso.op (etalePullbackPointFiberIso f x).symm) (piFunctor.obj M))

section LocalPullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (Type (max u v))]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback f).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type (max u v)))

/-- Pullback of a section on any source étale object, using the adjunction unit. -/
def etaleSectionsPullbackOn (U : Y.Etale) :
    G.obj.obj (op U) ⟶
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.obj
        (op ((smallEtalePullback f).obj U)) :=
  (((smallEtalePullback f).sheafAdjunctionContinuous
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op U) ≫
    ((smallEtalePullback f).sheafPushforwardContinuousObjObjIso (Type (max u v))
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) U).hom

/-- Restriction of a source section commutes with its unit pullback. -/
theorem etaleSectionsPullbackOn_restrict {U V : Y.Etale} (i : V ⟶ U) :
    G.obj.map i.op ≫ etaleSectionsPullbackOn f G V =
      etaleSectionsPullbackOn f G U ≫
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map
          ((smallEtalePullback f).map i).op := by
  exact ((((smallEtalePullback f).sheafAdjunctionContinuous
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom ≫
    (((smallEtalePullback f).sheafPushforwardContinuousCompSheafToPresheafIso
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology).app
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).hom).naturality i.op

/-- The cocone of unit germs on source pointed étale neighborhoods. -/
theorem etaleUnitGerm_cocone (x : GeometricPoint X)
    {U V : Y.Etale} (i : U ⟶ V)
    (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U) :
    G.obj.map i.op ≫ etaleSectionsPullbackOn f G U ≫
        x.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f x U a)
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj =
      etaleSectionsPullbackOn f G V ≫
        x.toSmallEtalePoint.toPresheafFiber _
          (etalePullbackPointLift f x V
            ((etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.map i a))
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj := by
  rw [← Category.assoc, etaleSectionsPullbackOn_restrict, Category.assoc,
    GrothendieckTopology.Point.toPresheafFiber_w, etalePullbackPointLift_naturality]

/-- The canonical map from the source stalk to the inverse-image stalk, induced by unit germs. -/
def etaleInverseImageStalkMap (x : GeometricPoint X) :
    Etale.stalk (etalePullbackGeometricPoint f x) G.obj ⟶
      Etale.stalk x ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj :=
  (etalePullbackGeometricPoint f x).toSmallEtalePoint.presheafFiberDesc
    (fun U a ↦ etaleSectionsPullbackOn f G U ≫
      x.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f x U a)
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj)
    (fun _ _ i a ↦ etaleUnitGerm_cocone f G x i a)

/-- The specified forward comparison carries a source germ to its unit germ.
This computation uses only the colimit construction, independently of invertibility. -/
theorem etaleInverseImageStalkMap_unit_germ (x : GeometricPoint X) (U : Y.Etale)
    (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U) :
    (etalePullbackGeometricPoint f x).toSmallEtalePoint.toPresheafFiber U a G.obj ≫
        etaleInverseImageStalkMap f G x =
      etaleSectionsPullbackOn f G U ≫
        x.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f x U a)
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj := by
  exact (etalePullbackGeometricPoint f x).toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
    (fun U a ↦ etaleSectionsPullbackOn f G U ≫
      x.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f x U a)
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj)
    (fun _ _ i a ↦ etaleUnitGerm_cocone f G x i a) U a

/-- Stacks 03Q1: the specified unit-germ map is invertible.
Under the skyscraper adjunctions, precomposition with this map is the
bijection induced by `etalePullbackSkyscraperIso` and the actual inverse-image
adjunction (constructed by left Kan extension followed by sheafification). -/
theorem etaleInverseImageStalkMap_isIso (x : GeometricPoint X) :
    IsIso (etaleInverseImageStalkMap f G x) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  let p := x.toSmallEtalePoint
  let q := (etalePullbackGeometricPoint f x).toSmallEtalePoint
  let H := (Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G
  let adj := (smallEtalePullback f).sheafAdjunctionContinuous
    (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology
  let e := ((p.skyscraperSheafAdjunction.homEquiv H M).trans
    (adj.homEquiv G (p.skyscraperSheaf M))).trans
    (Iso.homCongr (Iso.refl G) (etalePullbackSkyscraperIso f x M))
  have he : ∀ h : p.presheafFiber.obj H.obj ⟶ M,
      e h = q.skyscraperSheafAdjunction.homEquiv G M
        (etaleInverseImageStalkMap f G x ≫ h) := by
    intro h
    apply (fullyFaithfulSheafToPresheaf Y.smallEtaleTopology (Type (max u v))).map_injective
    apply NatTrans.ext
    funext U
    apply Pi.hom_ext
    intro a
    change (adj.unit.app G).hom.app U ≫
        (p.skyscraperSheafAdjunction.homEquiv H M h).hom.app
          (op ((smallEtalePullback f).obj U.unop)) ≫
        Pi.map' (etalePullbackPointLift f x U.unop) (fun _ ↦ 𝟙 M) ≫ Pi.π _ a =
      (q.skyscraperSheafAdjunction.homEquiv G M
        (etaleInverseImageStalkMap f G x ≫ h)).hom.app U ≫ Pi.π _ a
    erw [q.skyscraperSheafAdjunction_homEquiv_apply_hom,
      q.skyscraperPresheafHomEquiv_app_π]
    simp only [Pi.map'_comp_π, Category.comp_id]
    erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom,
      p.skyscraperPresheafHomEquiv_app_π]
    change etaleSectionsPullbackOn f G U.unop ≫
      p.toPresheafFiber _ (etalePullbackPointLift f x U.unop a) H.obj ≫ h = _
    rw [← Category.assoc, ← etaleInverseImageStalkMap_unit_germ, Category.assoc]

  have hb := e.bijective
  have heq : (e : (p.presheafFiber.obj H.obj ⟶ M) → _) =
      fun h ↦ q.skyscraperSheafAdjunction.homEquiv G M
        (etaleInverseImageStalkMap f G x ≫ h) := funext he
  rw [heq] at hb
  exact hb.of_comp_left (q.skyscraperSheafAdjunction.homEquiv G M).injective

/-- The canonical geometric stalk comparison, oriented from inverse image to source. -/
def etaleInverseImageStalkIso (x : GeometricPoint X) :
    Etale.stalk x ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj ≅
      Etale.stalk (etalePullbackGeometricPoint f x) G.obj :=
  letI := etaleInverseImageStalkMap_isIso f G x
  (asIso (etaleInverseImageStalkMap f G x)).symm

/-- The comparison sends the germ of the unit pullback to the original germ. -/
theorem etaleInverseImageStalkIso_unit_germ (x : GeometricPoint X) (U : Y.Etale)
    (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U) :
    etaleSectionsPullbackOn f G U ≫
        x.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f x U a)
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj ≫
        (etaleInverseImageStalkIso f G x).hom =
      (etalePullbackGeometricPoint f x).toSmallEtalePoint.toPresheafFiber U a G.obj := by
  have h := etaleInverseImageStalkMap_unit_germ f G x U a
  letI := etaleInverseImageStalkMap_isIso f G x
  rw [← Category.assoc]
  change _ ≫ inv (etaleInverseImageStalkMap f G x) = _
  rw [← h, Category.assoc]
  simp [etaleInverseImageStalkMap]

/-- An inverse-image section is locally the pullback of a source section.
The target refinement carries the given geometric point, and both arrows preserve
its lift. In particular, the sought source section is an existential output. -/
theorem exists_etaleSectionsPullbackOn_local (x : GeometricPoint X)
    (V : X.Etale) (b : x.toSmallEtalePoint.fiber.obj V)
    (t : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.obj (op V)) :
    ∃ (U : Y.Etale)
      (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U)
      (s : G.obj.obj (op U)) (W : X.Etale)
      (c : x.toSmallEtalePoint.fiber.obj W) (i : W ⟶ V)
      (j : W ⟶ (smallEtalePullback f).obj U),
      x.toSmallEtalePoint.fiber.map i c = b ∧
      x.toSmallEtalePoint.fiber.map j c = etalePullbackPointLift f x U a ∧
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map i.op t =
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map j.op
          (etaleSectionsPullbackOn f G U s) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  letI : LocallySmall.{u} X.Etale := locallySmall_self _
  let p := x.toSmallEtalePoint
  let q := (etalePullbackGeometricPoint f x).toSmallEtalePoint
  let H := ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj
  let e := etaleInverseImageStalkIso f G x
  obtain ⟨U, a, s, hs⟩ := q.toPresheafFiber_jointly_surjective (P := G.obj)
    (e.hom (p.toPresheafFiber V b H t))
  have hg : p.toPresheafFiber ((smallEtalePullback f).obj U)
      (etalePullbackPointLift f x U a) H (etaleSectionsPullbackOn f G U s) =
        p.toPresheafFiber V b H t := by
    apply e.toEquiv.injective
    exact (congrArg (fun k ↦ k s)
      (etaleInverseImageStalkIso_unit_germ f G x U a)).trans hs
  obtain ⟨⟨W, c⟩, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ :=
    IsCofilteredOrEmpty.cone_objs (C := p.fiber.Elements) ⟨V, b⟩
      ⟨(smallEtalePullback f).obj U, etalePullbackPointLift f x U a⟩
  have he : p.toPresheafFiber W c H (H.map i.op t) =
      p.toPresheafFiber W c H (H.map j.op (etaleSectionsPullbackOn f G U s)) := by
    rw [p.toPresheafFiber_w_apply, p.toPresheafFiber_w_apply, hi, hj]
    exact hg.symm
  obtain ⟨Z, k, d, hk, heq⟩ := (p.toPresheafFiber_eq_iff' W c _ _).mp he
  refine ⟨U, a, s, Z, d, k ≫ i, k ≫ j, ?_, ?_, ?_⟩
  · change p.fiber.map (k ≫ i) d = b
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hi
  · change p.fiber.map (k ≫ j) d = etalePullbackPointLift f x U a
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hj
  · simpa [Functor.map_comp] using heq

/-- A local representative on the actual base-changed chart, together with its
source germ and all further target refinements. The section comparison is an
output; no equality of sections is assumed. -/
theorem exists_etaleSectionsPullbackOn_local_with_germ (x : GeometricPoint X)
    (V : X.Etale) (b : x.toSmallEtalePoint.fiber.obj V)
    (t : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.obj (op V)) :
    ∃ (U : Y.Etale)
      (a : (etalePullbackGeometricPoint f x).toSmallEtalePoint.fiber.obj U)
      (s : G.obj.obj (op U)) (W : X.Etale)
      (c : x.toSmallEtalePoint.fiber.obj W) (i : W ⟶ V)
      (j : W ⟶ (smallEtalePullback f).obj U),
      x.toSmallEtalePoint.fiber.map i c = b ∧
      x.toSmallEtalePoint.fiber.map j c = etalePullbackPointLift f x U a ∧
      (etalePullbackGeometricPoint f x).toSmallEtalePoint.toPresheafFiber U a G.obj s =
        (etaleInverseImageStalkIso f G x).hom
          (x.toSmallEtalePoint.toPresheafFiber V b
            ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj t) ∧
      ∀ (Z : X.Etale) (k : Z ⟶ W),
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map (k ≫ i).op t =
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map (k ≫ j).op
            (etaleSectionsPullbackOn f G U s) := by
  obtain ⟨U, a, s, W, c, i, j, hi, hj, h⟩ :=
    exists_etaleSectionsPullbackOn_local f G x V b t
  refine ⟨U, a, s, W, c, i, j, hi, hj, ?_, ?_⟩
  · have he := congrArg
      (x.toSmallEtalePoint.toPresheafFiber W c
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj) h
    rw [x.toSmallEtalePoint.toPresheafFiber_w_apply,
      x.toSmallEtalePoint.toPresheafFiber_w_apply, hi, hj] at he
    have hu := congrArg (fun k => k s)
      (etaleInverseImageStalkIso_unit_germ f G x U a)
    exact hu.symm.trans (congrArg (etaleInverseImageStalkIso f G x).hom he.symm)
  · intro Z k
    simpa [Functor.map_comp] using
      congrArg (((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map k.op) h

/-- Further target refinement preserves a local pullback representation. -/
theorem etaleSectionsPullbackOn_local_refine
    {U : Y.Etale} {V W Z : X.Etale}
    (s : G.obj.obj (op U))
    (t : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.obj (op V))
    (i : W ⟶ V) (j : W ⟶ (smallEtalePullback f).obj U) (k : Z ⟶ W)
    (h : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map i.op t =
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map j.op
        (etaleSectionsPullbackOn f G U s)) :
    ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map (k ≫ i).op t =
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map (k ≫ j).op
        (etaleSectionsPullbackOn f G U s) := by
  simpa [Functor.map_comp] using
    congrArg (((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map k.op) h

end LocalPullback


/-- The canonical comparison of iterated inverse image with inverse image along
the composite for arbitrary coefficient universes, obtained by mating the
explicit iterated base-change isomorphism. The scheme and coefficient universes
are independent; the legacy `etaleInverseImageCompIso` remains available. -/
def etaleInverseImageCompIsoOfCoefficients {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology (Type v)]
    [HasWeakSheafify Z.smallEtaleTopology (Type v)]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type v, (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage f (Type v) ⋙ Sheaf.smallEtaleInverseImage g (Type v) ≅
      Sheaf.smallEtaleInverseImage (g ≫ f) (Type v) :=
  ((conjugateIsoEquiv
    (((smallEtalePullback f).sheafAdjunctionContinuous (Type v)
      Y.smallEtaleTopology X.smallEtaleTopology).comp
      ((smallEtalePullback g).sheafAdjunctionContinuous (Type v)
        X.smallEtaleTopology Z.smallEtaleTopology))
    ((smallEtalePullback (g ≫ f)).sheafAdjunctionContinuous (Type v)
      Y.smallEtaleTopology Z.smallEtaleTopology)).symm
    (Functor.sheafPushforwardContinuousComp'
      (F := smallEtalePullback f) (G := smallEtalePullback g)
      (FG := smallEtalePullback (g ≫ f))
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm
      (Type v) Y.smallEtaleTopology X.smallEtaleTopology Z.smallEtaleTopology)).symm

/-- On sections the composite comparison carries the double unit to the unit
for the composite morphism, restricted along the canonical base-change isomorphism. -/
theorem etaleInverseImageCompIsoOfCoefficients_unit {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology (Type (max u v))]
    [HasWeakSheafify Z.smallEtaleTopology (Type (max u v))]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v),
      (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ Type (max u v),
      (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type (max u v))) (U : Y.Etale) :
    etaleSectionsPullbackOn f G U ≫
      etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)
        ((smallEtalePullback f).obj U) ≫
      ((etaleInverseImageCompIsoOfCoefficients f g).hom.app G).hom.app
        (op ((smallEtalePullback g).obj ((smallEtalePullback f).obj U))) =
    etaleSectionsPullbackOn (g ≫ f) G U ≫
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app U).op := by
  have h := unit_conjugateEquiv_symm
    ((smallEtalePullback (g ≫ f)).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology Z.smallEtaleTopology)
    (((smallEtalePullback f).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology X.smallEtaleTopology).comp
      ((smallEtalePullback g).sheafAdjunctionContinuous (Type (max u v))
        X.smallEtaleTopology Z.smallEtaleTopology))
    (Functor.sheafPushforwardContinuousComp'
      (F := smallEtalePullback f) (G := smallEtalePullback g)
      (FG := smallEtalePullback (g ≫ f))
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology Z.smallEtaleTopology).inv G
  have h' := congrArg (fun k ↦ k.hom.app (op U)) h
  simpa [etaleSectionsPullbackOn, etaleInverseImageCompIsoOfCoefficients,
    Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans,
    Functor.sheafPushforwardContinuousObjObjIso, Adjunction.comp_unit_app] using h'.symm


section IteratedPullback

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology (Type (max u v))]
    [HasWeakSheafify Z.smallEtaleTopology (Type (max u v))]
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback g).op.HasLeftKanExtension P]
    (G : Sheaf Y.smallEtaleTopology (Type (max u v)))

/-- The canonical comparison of iterated inverse image with inverse image along
 the composite, obtained by mating the explicit iterated base-change isomorphism. -/
def etaleInverseImageCompIso
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage f (Type (max u v)) ⋙ Sheaf.smallEtaleInverseImage g (Type (max u v)) ≅
      Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v)) :=
  ((conjugateIsoEquiv
    (((smallEtalePullback f).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology X.smallEtaleTopology).comp
      ((smallEtalePullback g).sheafAdjunctionContinuous (Type (max u v))
        X.smallEtaleTopology Z.smallEtaleTopology))
    ((smallEtalePullback (g ≫ f)).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology Z.smallEtaleTopology)).symm
    (Functor.sheafPushforwardContinuousComp'
      (F := smallEtalePullback f) (G := smallEtalePullback g)
      (FG := smallEtalePullback (g ≫ f))
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology Z.smallEtaleTopology)).symm

/-- On sections the composite comparison carries the double unit to the unit
for the composite morphism, restricted along the canonical base-change isomorphism. -/
theorem etaleInverseImageCompIso_unit
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P]
    (U : Y.Etale) :
    etaleSectionsPullbackOn f G U ≫
      etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)
        ((smallEtalePullback f).obj U) ≫
      ((etaleInverseImageCompIso f g).hom.app G).hom.app
        (op ((smallEtalePullback g).obj ((smallEtalePullback f).obj U))) =
    etaleSectionsPullbackOn (g ≫ f) G U ≫
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app U).op := by
  have h := unit_conjugateEquiv_symm
    ((smallEtalePullback (g ≫ f)).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology Z.smallEtaleTopology)
    (((smallEtalePullback f).sheafAdjunctionContinuous (Type (max u v))
      Y.smallEtaleTopology X.smallEtaleTopology).comp
      ((smallEtalePullback g).sheafAdjunctionContinuous (Type (max u v))
        X.smallEtaleTopology Z.smallEtaleTopology))
    (Functor.sheafPushforwardContinuousComp'
      (F := smallEtalePullback f) (G := smallEtalePullback g)
      (FG := smallEtalePullback (g ≫ f))
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm
      (Type (max u v)) Y.smallEtaleTopology X.smallEtaleTopology Z.smallEtaleTopology).inv G
  have h' := congrArg (fun k ↦ k.hom.app (op U)) h
  simpa [etaleSectionsPullbackOn, etaleInverseImageCompIso,
    Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp,
    Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans,
    Functor.sheafPushforwardContinuousObjObjIso, Adjunction.comp_unit_app] using h'.symm

/-! Compatibility of iterated and direct pullback constructions, with all
transport maps explicit. The proofs use unit germs and the canonical
base-change isomorphism. -/

/-- Transport of a pointed lift under the canonical iterated base-change isomorphism. -/
theorem etalePullbackPointLift_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ X) (z : GeometricPoint Z) (U : Y.Etale)
    (a : (etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z)).toSmallEtalePoint.fiber.obj U) :
    z.toSmallEtalePoint.fiber.map
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app U)
        (etalePullbackPointLift g z _ (etalePullbackPointLift f (etalePullbackGeometricPoint g z) U a)) =
      etalePullbackPointLift (g ≫ f) z U
        (eqToHom (congrArg (fun q : GeometricPoint Y ↦ q.toSmallEtalePoint.fiber.obj U)
          (etalePullbackGeometricPoint_comp f g z)) a) := by
  apply Over.OverMorphism.ext
  change (etalePullbackPointLift g z _
      (etalePullbackPointLift f (etalePullbackGeometricPoint g z) U a)).left ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app U).left = _
  apply pullback.hom_ext
  · simp [etalePullbackPointLift]
    change a.left = a.left
    rfl
  · simp [etalePullbackPointLift]

/-- The stalk comparison for the iterated inverse image agrees with the direct
comparison after transporting the composite geometric point. -/
theorem etaleInverseImageStalkIso_comp
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P]
    (z : GeometricPoint Z) :
    z.toSmallEtalePoint.presheafFiber.map
        ((etaleInverseImageCompIso f g).hom.app G).hom ≫
      (etaleInverseImageStalkIso (g ≫ f) G z).hom ≫
      eqToHom (congrArg (fun q : GeometricPoint Y ↦ Etale.stalk q G.obj)
        (etalePullbackGeometricPoint_comp f g z).symm) =
    (etaleInverseImageStalkIso g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) z).hom ≫
      (etaleInverseImageStalkIso f G (etalePullbackGeometricPoint g z)).hom := by
  let q := etalePullbackGeometricPoint g z
  let r := etalePullbackGeometricPoint f q
  let H := (Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G
  let K := (Sheaf.smallEtaleInverseImage g (Type (max u v))).obj H
  let L := (Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G
  let ef := etaleInverseImageStalkIso f G q
  let eg := etaleInverseImageStalkIso g H z
  apply (cancel_epi (ef.inv ≫ eg.inv)).mp
  apply r.toSmallEtalePoint.presheafFiber_hom_ext
  intro U a
  have hf : r.toSmallEtalePoint.toPresheafFiber U a G.obj ≫ ef.inv =
      etaleSectionsPullbackOn f G U ≫
        q.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f q U a) H.obj :=
    etaleInverseImageStalkMap_unit_germ f G q U a
  have hg : q.toSmallEtalePoint.toPresheafFiber _ (etalePullbackPointLift f q U a) H.obj ≫
      eg.inv = etaleSectionsPullbackOn g H ((smallEtalePullback f).obj U) ≫
        z.toSmallEtalePoint.toPresheafFiber _
          (etalePullbackPointLift g z _ (etalePullbackPointLift f q U a)) K.obj :=
    etaleInverseImageStalkMap_unit_germ g H z _ (etalePullbackPointLift f q U a)
  have transport (r₀ r₁ : GeometricPoint Y) (h : r₀ = r₁)
      (a : r₀.toSmallEtalePoint.fiber.obj U) :
      r₁.toSmallEtalePoint.toPresheafFiber U
        (eqToHom (congrArg (fun q : GeometricPoint Y ↦ q.toSmallEtalePoint.fiber.obj U) h) a) G.obj ≫
        eqToHom (congrArg (fun q : GeometricPoint Y ↦ Etale.stalk q G.obj) h.symm) =
      r₀.toSmallEtalePoint.toPresheafFiber U a G.obj := by
    subst r₁
    simp
  have hleft : r.toSmallEtalePoint.toPresheafFiber U a G.obj ≫
      (ef.inv ≫ eg.inv) ≫ z.toSmallEtalePoint.presheafFiber.map
        ((etaleInverseImageCompIso f g).hom.app G).hom ≫
      (etaleInverseImageStalkIso (g ≫ f) G z).hom ≫
      eqToHom (congrArg (fun q : GeometricPoint Y ↦ Etale.stalk q G.obj)
        (etalePullbackGeometricPoint_comp f g z).symm) =
      r.toSmallEtalePoint.toPresheafFiber U a G.obj := by
    simp only [← Category.assoc]
    rw [hf]
    simp only [Category.assoc]
    rw [← Category.assoc (q.toSmallEtalePoint.toPresheafFiber _
      (etalePullbackPointLift f q U a) H.obj) eg.inv, hg]
    simp only [Category.assoc]
    rw [z.toSmallEtalePoint.toPresheafFiber_naturality_assoc]
    simp only [← Category.assoc]
    have hu := etaleInverseImageCompIso_unit f g G U
    rw [← Category.assoc] at hu
    rw [hu]
    simp only [Category.assoc]
    erw [z.toSmallEtalePoint.toPresheafFiber_w_assoc]
    rw [etalePullbackPointLift_comp]
    simp only [← Category.assoc]
    have hd := etaleInverseImageStalkIso_unit_germ (g ≫ f) G z U
      (eqToHom (congrArg (fun q : GeometricPoint Y ↦ q.toSmallEtalePoint.fiber.obj U)
        (etalePullbackGeometricPoint_comp f g z)) a)
    rw [← Category.assoc] at hd
    rw [hd]
    exact transport _ _ (etalePullbackGeometricPoint_comp f g z) a
  change r.toSmallEtalePoint.toPresheafFiber U a G.obj ≫
    (ef.inv ≫ eg.inv) ≫ _ = r.toSmallEtalePoint.toPresheafFiber U a G.obj ≫
      (ef.inv ≫ eg.inv) ≫ eg.hom ≫ ef.hom
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using hleft


/-- A local representation remains an equality after any further scheme base change.
Both sections are pulled back by the unit for `g`, and both neighborhood arrows
are the actual base-changed arrows. -/
theorem etaleSectionsPullbackOn_local_baseChange
    {U : Y.Etale} {V W : X.Etale}
    (s : G.obj.obj (op U))
    (t : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.obj (op V))
    (i : W ⟶ V) (j : W ⟶ (smallEtalePullback f).obj U)
    (h : ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map i.op t =
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G).obj.map j.op
        (etaleSectionsPullbackOn f G U s)) :
    ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.map
        ((smallEtalePullback g).map i).op
        (etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) V t) =
      ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.map
        ((smallEtalePullback g).map j).op
        (etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)
          ((smallEtalePullback f).obj U) (etaleSectionsPullbackOn f G U s)) := by
  have hi := congrArg (fun k ↦ k t)
    (etaleSectionsPullbackOn_restrict g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) i)
  have hj := congrArg (fun k ↦ k (etaleSectionsPullbackOn f G U s))
    (etaleSectionsPullbackOn_restrict g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) j)
  exact hi.symm.trans ((congrArg
    (etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) W) h).trans hj)


/-- The two geometric stalk comparisons send a double unit germ to its original
source germ. This is the computation rule for the iterated stalk comparison. -/
theorem etaleInverseImageStalkIso_iterated_unit_germ (z : GeometricPoint Z)
    (U : Y.Etale)
    (a : (etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z)).toSmallEtalePoint.fiber.obj U) :
    etaleSectionsPullbackOn f G U ≫
      etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)
        ((smallEtalePullback f).obj U) ≫
      z.toSmallEtalePoint.toPresheafFiber _
        (etalePullbackPointLift g z ((smallEtalePullback f).obj U)
          (etalePullbackPointLift f (etalePullbackGeometricPoint g z) U a))
        ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
          ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj ≫
      (etaleInverseImageStalkIso g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) z).hom ≫
      (etaleInverseImageStalkIso f G (etalePullbackGeometricPoint g z)).hom =
    (etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z)).toSmallEtalePoint.toPresheafFiber U a G.obj := by
  have h := etaleInverseImageStalkIso_unit_germ g
    ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G) z
    ((smallEtalePullback f).obj U)
    (etalePullbackPointLift f (etalePullbackGeometricPoint g z) U a)
  have h' := congrArg (fun k ↦ etaleSectionsPullbackOn f G U ≫ k ≫
    (etaleInverseImageStalkIso f G (etalePullbackGeometricPoint g z)).hom) h
  simp only [Category.assoc] at h'
  exact h'.trans
    (etaleInverseImageStalkIso_unit_germ f G (etalePullbackGeometricPoint g z) U a)

/-- A section of an iterated inverse image is locally the double unit pullback of
an original source section. The source section and both pointed neighborhoods
are outputs, and the final refinement preserves the specified geometric point. -/
theorem exists_etaleSectionsPullbackOn_iterated_local (z : GeometricPoint Z)
    (V : Z.Etale) (b : z.toSmallEtalePoint.fiber.obj V)
    (t : ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.obj (op V)) :
    ∃ (U : Y.Etale)
      (a : (etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z)).toSmallEtalePoint.fiber.obj U)
      (s : G.obj.obj (op U)) (W : Z.Etale)
      (c : z.toSmallEtalePoint.fiber.obj W) (i : W ⟶ V)
      (j : W ⟶ (smallEtalePullback g).obj ((smallEtalePullback f).obj U)),
      z.toSmallEtalePoint.fiber.map i c = b ∧
      z.toSmallEtalePoint.fiber.map j c =
        etalePullbackPointLift g z ((smallEtalePullback f).obj U)
          (etalePullbackPointLift f (etalePullbackGeometricPoint g z) U a) ∧
      ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.map i.op t =
      ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
        ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.map j.op
        (etaleSectionsPullbackOn g ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)
          ((smallEtalePullback f).obj U) (etaleSectionsPullbackOn f G U s)) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  letI : LocallySmall.{u} Z.Etale := locallySmall_self _
  let q := etalePullbackGeometricPoint g z
  let p := z.toSmallEtalePoint
  let r := (etalePullbackGeometricPoint f q).toSmallEtalePoint
  let H := (Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G
  let K := ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj H).obj
  let e := etaleInverseImageStalkIso g H z ≪≫ etaleInverseImageStalkIso f G q
  obtain ⟨U, a, s, hs⟩ := r.toPresheafFiber_jointly_surjective (P := G.obj)
    (e.hom (p.toPresheafFiber V b K t))
  let d := etalePullbackPointLift f q U a
  let d' := etalePullbackPointLift g z ((smallEtalePullback f).obj U) d
  let s' := etaleSectionsPullbackOn g H ((smallEtalePullback f).obj U)
    (etaleSectionsPullbackOn f G U s)
  have hg : p.toPresheafFiber _ d' K s' = p.toPresheafFiber V b K t := by
    apply e.toEquiv.injective
    change (etaleInverseImageStalkIso f G q).hom
      ((etaleInverseImageStalkIso g H z).hom
        (p.toPresheafFiber _ d' K s')) = _
    rw [show (etaleInverseImageStalkIso g H z).hom
        (p.toPresheafFiber _ d' K s') =
        q.toSmallEtalePoint.toPresheafFiber _ d H.obj (etaleSectionsPullbackOn f G U s) from
      congrArg (fun k ↦ k (etaleSectionsPullbackOn f G U s))
        (etaleInverseImageStalkIso_unit_germ g H z _ d)]
    exact (congrArg (fun k ↦ k s)
      (etaleInverseImageStalkIso_unit_germ f G q U a)).trans hs
  obtain ⟨⟨W, c⟩, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ :=
    IsCofilteredOrEmpty.cone_objs (C := p.fiber.Elements) ⟨V, b⟩
      ⟨(smallEtalePullback g).obj ((smallEtalePullback f).obj U), d'⟩
  have he : p.toPresheafFiber W c K (K.map i.op t) =
      p.toPresheafFiber W c K (K.map j.op s') := by
    rw [p.toPresheafFiber_w_apply, p.toPresheafFiber_w_apply, hi, hj]
    exact hg.symm
  obtain ⟨T, k, d, hk, heq⟩ := (p.toPresheafFiber_eq_iff' W c _ _).mp he
  refine ⟨U, a, s, T, d, k ≫ i, k ≫ j, ?_, ?_, ?_⟩
  · change p.fiber.map (k ≫ i) d = b
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hi
  · change p.fiber.map (k ≫ j) d = d'
    rw [Functor.map_comp, ConcreteCategory.comp_apply, hk]
    exact hj
  · simpa [Functor.map_comp] using heq

/-- A local representation for an iterated inverse-image section transports
along the canonical pullback comparison to a representation for the direct
inverse image of the composite. -/
theorem etaleSectionsPullbackOn_local_comp
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P]
    (z : GeometricPoint Z) (V : Z.Etale)
    (b : z.toSmallEtalePoint.fiber.obj V)
    (t : ((Sheaf.smallEtaleInverseImage g (Type (max u v))).obj
      ((Sheaf.smallEtaleInverseImage f (Type (max u v))).obj G)).obj.obj (op V)) :
    ∃ (U : Y.Etale)
      (a₀ : (etalePullbackGeometricPoint f (etalePullbackGeometricPoint g z)).toSmallEtalePoint.fiber.obj U)
      (a : (etalePullbackGeometricPoint (g ≫ f) z).toSmallEtalePoint.fiber.obj U)
      (s : G.obj.obj (op U)) (W : Z.Etale)
      (c : z.toSmallEtalePoint.fiber.obj W) (i : W ⟶ V)
      (j : W ⟶ (smallEtalePullback g).obj ((smallEtalePullback f).obj U)),
      z.toSmallEtalePoint.fiber.map i c = b ∧
      a = eqToHom (congrArg (fun q : GeometricPoint Y ↦
        q.toSmallEtalePoint.fiber.obj U) (etalePullbackGeometricPoint_comp f g z)) a₀ ∧
      z.toSmallEtalePoint.fiber.map (j ≫
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f (g ≫ f)).inv.app U) c =
        etalePullbackPointLift (g ≫ f) z U a ∧
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map i.op
          (((etaleInverseImageCompIso f g).hom.app G).hom.app (op V) t) =
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map
          (j ≫ (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f (g ≫ f)).inv.app U).op
        (etaleSectionsPullbackOn (g ≫ f) G U s) := by
  obtain ⟨U, a, s, W, c, i, j, hi, hj, ht⟩ :=
    exists_etaleSectionsPullbackOn_local (g ≫ f) G z V b
      (((etaleInverseImageCompIso f g).hom.app G).hom.app (op V) t)
  let e := MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f (g ≫ f)
  let h := etalePullbackGeometricPoint_comp f g z
  refine ⟨U, eqToHom (congrArg (fun q : GeometricPoint Y ↦
    q.toSmallEtalePoint.fiber.obj U) h.symm) a, a, s, W, c, i,
    j ≫ e.hom.app U, hi, ?_, ?_, ?_⟩
  · simp only [eqToHom_refl]
    change a = a
    rfl
  · simpa only [e, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using hj
  · simpa only [e, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using ht


/-- Restricting a transported direct local representation along a further
neighborhood arrow preserves its equality. -/
theorem etaleSectionsPullbackOn_local_comp_refine
    [∀ P : Y.Etaleᵒᵖ ⥤ Type (max u v), (smallEtalePullback (g ≫ f)).op.HasLeftKanExtension P]
    {U : Y.Etale} {V W Z' : Z.Etale}
    (s : G.obj.obj (op U))
    (t : ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.obj (op V))
    (i : W ⟶ V) (j : W ⟶ (smallEtalePullback (g ≫ f)).obj U) (k : Z' ⟶ W)
    (h : ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map i.op t =
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map j.op
        (etaleSectionsPullbackOn (g ≫ f) G U s)) :
    ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map (k ≫ i).op t =
      ((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map (k ≫ j).op
        (etaleSectionsPullbackOn (g ≫ f) G U s) := by
  simpa [Functor.map_comp] using
    congrArg (((Sheaf.smallEtaleInverseImage (g ≫ f) (Type (max u v))).obj G).obj.map k.op) h

end IteratedPullback


end AlgebraicGeometry.Scheme

end
