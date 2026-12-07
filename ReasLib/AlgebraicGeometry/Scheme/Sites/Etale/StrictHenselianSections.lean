module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v w

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (A : Type w) [Category.{v} A]
variable [HasColimitsOfSize.{u, u + 1} A] [HasColimitsOfSize.{u, u} A]

/-- Étale presheaves admit pointwise left Kan extensions to schemes over the base. -/
private abbrev sectionsExtensionExists (S : Scheme.{u}) (P : S.Etaleᵒᵖ ⥤ A) :
    (Etale.forget S).op.HasLeftKanExtension P :=
  (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (Etale.forget S).op P (fun Y ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (Etale.forget S).op Y)) _)).hasInitial

/-- Evaluation of the étale presheaf's left Kan extension at a scheme over the base. -/
def strictHenselianSections {S X : Scheme.{u}} (p : X ⟶ S) :
    Sheaf S.smallEtaleTopology A ⥤ A :=
  sheafToPresheaf S.smallEtaleTopology A ⋙ (@Functor.lan _ _ _ _ (Etale.forget S).op _ _ (sectionsExtensionExists A S)) ⋙
    (CategoryTheory.evaluation (Over S)ᵒᵖ A).obj (op (Over.mk p))

/-- Kan-model sections are evaluated on the specified scheme over the base. -/
theorem strictHenselianSections_obj {S X : Scheme.{u}} (p : X ⟶ S)
    (F : Sheaf S.smallEtaleTopology A) :
    (strictHenselianSections A p).obj F =
      ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).obj (op (Over.mk p)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pullback in the Kan-model sections construction is natural in the sheaf. -/
theorem strictHenselianSectionsPullback_naturality {S X Y : Scheme.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (comparison : Y ⟶ X)
    (comparison_over : comparison ≫ p = q) {F G : Sheaf S.smallEtaleTopology A}
    (morphism : F ⟶ G) :
    (strictHenselianSections A p).map morphism ≫
        ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op G.obj
      (sectionsExtensionExists A S G.obj))).map
          (Over.homMk comparison comparison_over).op =
      ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map
          (Over.homMk comparison comparison_over).op ≫
        (strictHenselianSections A q).map morphism := by
  letI := sectionsExtensionExists A S
  exact (((Etale.forget S).op.lan.map morphism.hom).naturality
    (Over.homMk comparison comparison_over : Over.mk q ⟶ Over.mk p).op).symm

/-- Pullback of Kan-model sections is the action of the canonical extension on an
over-base morphism. -/
def strictHenselianSectionsPullback {S X Y : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (comparison : Y ⟶ X) (comparison_over : comparison ≫ p = q) :
    strictHenselianSections A p ⟶ strictHenselianSections A q where
  app F := ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map
    (Over.homMk comparison comparison_over).op
  naturality := fun _ _ morphism ↦
    strictHenselianSectionsPullback_naturality A comparison comparison_over morphism

/-- Each component of Kan-model sections pullback is the extension's map. -/
theorem strictHenselianSectionsPullback_app {S X Y : Scheme.{u}}
    {p : X ⟶ S} {q : Y ⟶ S} (comparison : Y ⟶ X)
    (comparison_over : comparison ≫ p = q) (F : Sheaf S.smallEtaleTopology A) :
    (strictHenselianSectionsPullback A comparison comparison_over).app F =
      ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map
        (Over.homMk comparison comparison_over).op := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composing a lift from a pointed neighborhood with its geometric closed point
gives a point over the base. -/
theorem sectionsToStalkCocone_over {S X : Scheme.{u}} {s : GeometricPoint S}
    {p : X ⟶ S} (neighborhood : StrictHenselianNeighborhood s p)
    (U : CostructuredArrow (Etale.forget S).op (op (Over.mk p))) :
    (neighborhood.closedPoint ≫ U.hom.unop.left) ≫ U.left.unop.hom = s.hom := by
  have hover : U.hom.unop.left ≫ U.left.unop.hom = p := Over.w U.hom.unop
  rw [Category.assoc, hover, neighborhood.closedPoint_over]

set_option backward.isDefEq.respectTransparency false in
/-- The closed-point germs of sections represented on étale objects form a cocone. -/
theorem sectionsToStalkCocone_naturality {S X : Scheme.{u}} {s : GeometricPoint S}
    {p : X ⟶ S} (neighborhood : StrictHenselianNeighborhood s p)
    (F : Sheaf S.smallEtaleTopology A)
    {U V : CostructuredArrow (Etale.forget S).op (op (Over.mk p))} (morphism : U ⟶ V) :
    (CostructuredArrow.proj (Etale.forget S).op (op (Over.mk p)) ⋙ F.obj).map morphism ≫
        s.toSmallEtalePoint.toPresheafFiber V.left.unop
          (Over.homMk (neighborhood.closedPoint ≫ V.hom.unop.left)
            (sectionsToStalkCocone_over neighborhood V)) F.obj =
      s.toSmallEtalePoint.toPresheafFiber U.left.unop
        (Over.homMk (neighborhood.closedPoint ≫ U.hom.unop.left)
          (sectionsToStalkCocone_over neighborhood U)) F.obj ≫ 𝟙 _ := by
  have hpoint : s.toSmallEtalePoint.fiber.map morphism.left.unop
      (Over.homMk (neighborhood.closedPoint ≫ V.hom.unop.left)
        (sectionsToStalkCocone_over neighborhood V)) =
      Over.homMk (neighborhood.closedPoint ≫ U.hom.unop.left)
        (sectionsToStalkCocone_over neighborhood U) := by
    apply Over.OverMorphism.ext
    change (neighborhood.closedPoint ≫ V.hom.unop.left) ≫
      morphism.left.unop.left = neighborhood.closedPoint ≫ U.hom.unop.left
    rw [Category.assoc]
    congr 1
    exact congrArg (fun f ↦ f.left) (congrArg Quiver.Hom.unop (CostructuredArrow.w morphism))
  simpa only [Functor.comp_map, CostructuredArrow.proj_map, Quiver.Hom.op_unop, Category.comp_id, hpoint] using
    s.toSmallEtalePoint.toPresheafFiber_w morphism.left.unop
      (Over.homMk (neighborhood.closedPoint ≫ V.hom.unop.left)
        (sectionsToStalkCocone_over neighborhood V)) F.obj

/-- The cocone of closed-point germs on the diagram representing Kan-model sections. -/
private def sectionsToStalkCocone {S X : Scheme.{u}} {s : GeometricPoint S}
    {p : X ⟶ S} (neighborhood : StrictHenselianNeighborhood s p)
    (F : Sheaf S.smallEtaleTopology A) :
    Cocone (CostructuredArrow.proj (Etale.forget S).op (op (Over.mk p)) ⋙ F.obj) where
  pt := s.toSmallEtalePoint.sheafFiber.obj F
  ι := {
    app := fun U ↦ s.toSmallEtalePoint.toPresheafFiber U.left.unop
      (Over.homMk (neighborhood.closedPoint ≫ U.hom.unop.left)
        (sectionsToStalkCocone_over neighborhood U)) F.obj
    naturality := fun _ _ morphism ↦
      sectionsToStalkCocone_naturality A neighborhood F morphism }

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a neighborhood section along the normalized lift respects germ equivalence. -/
theorem StrictHenselianNeighborhood.stalkSectionsIso_hom_compatible
    {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) (F : Sheaf S.smallEtaleTopology A)
    {U V : S.Etale} (morphism : U ⟶ V) (point : s.toSmallEtalePoint.fiber.obj U) :
    F.obj.map morphism.op ≫
        ((@Functor.leftKanExtensionUnit _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).app (op U) ≫
        ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map (neighborhood.lift U point).op =
      ((@Functor.leftKanExtensionUnit _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).app (op V) ≫
        ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map
          (neighborhood.lift V (s.toSmallEtalePoint.fiber.map morphism point)).op := by
  letI := sectionsExtensionExists A S
  have hlift : neighborhood.lift U point ≫ (Etale.forget S).map morphism =
      neighborhood.lift V (s.toSmallEtalePoint.fiber.map morphism point) := by
    apply neighborhood.lift_unique
    change neighborhood.closedPoint ≫ (neighborhood.lift U point).left ≫
      morphism.left = point.left ≫ morphism.left
    rw [← Category.assoc, neighborhood.lift_closedPoint]
  rw [← Category.assoc,
    ((Etale.forget S).op.leftKanExtensionUnit F.obj).naturality morphism.op,
    Category.assoc, Functor.comp_map, ← Functor.map_comp]
  congr 2
  exact congrArg Quiver.Hom.op hlift

/-- The map from geometric stalks to Kan-model sections induced by normalized lifts. -/
private def stalkSectionsHom {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) (F : Sheaf S.smallEtaleTopology A) :
    s.toSmallEtalePoint.sheafFiber.obj F ⟶ (strictHenselianSections A p).obj F :=
  s.toSmallEtalePoint.presheafFiberDesc
    (fun U point ↦ ((@Functor.leftKanExtensionUnit _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).app (op U) ≫
      ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map (neighborhood.lift U point).op)
    (fun _ _ morphism point ↦
      neighborhood.stalkSectionsIso_hom_compatible A F morphism point)

/-- The map from Kan-model sections to geometric stalks induced by closed-point germs. -/
private def stalkSectionsInv {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) (F : Sheaf S.smallEtaleTopology A) :
    (strictHenselianSections A p).obj F ⟶ s.toSmallEtalePoint.sheafFiber.obj F :=
  ((@Functor.leftKanExtensionObjIsoColimit _ _ _ _ (Etale.forget S).op _ _ F.obj
      (fun Y ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (Etale.forget S).op Y)) _) (sectionsExtensionExists A S F.obj) (op (Over.mk p)))).hom ≫
    @colimit.desc _ _ _ _ _
      (@HasColimitsOfShape.has_colimit _ _ _ _
        (HasColimitsOfSize.has_colimits_of_shape (C := A)
          (CostructuredArrow (Etale.forget S).op (op (Over.mk p)))) _)
      (sectionsToStalkCocone A neighborhood F)

set_option backward.isDefEq.respectTransparency false in
/-- Normalized lift followed by the closed-point germ acts identically on stalks. -/
theorem StrictHenselianNeighborhood.stalkSectionsIso_hom_inv_id
    {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) (F : Sheaf S.smallEtaleTopology A) :
    stalkSectionsHom A neighborhood F ≫ stalkSectionsInv A neighborhood F = 𝟙 _ := by
  letI := sectionsExtensionExists A S
  letI : ∀ Y, HasColimit (CostructuredArrow.proj (Etale.forget S).op Y ⋙ F.obj) :=
    fun Y ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (Etale.forget S).op Y)) _
  apply s.toSmallEtalePoint.presheafFiber_hom_ext
  intro U point
  have hpoint : Over.homMk
      (neighborhood.closedPoint ≫ (neighborhood.lift U point).left)
      (sectionsToStalkCocone_over neighborhood
        (CostructuredArrow.mk (neighborhood.lift U point).op)) = point := by
    apply Over.OverMorphism.ext
    exact neighborhood.lift_closedPoint U point
  simp only [Category.assoc, stalkSectionsHom,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    stalkSectionsInv]
  erw [Functor.ι_leftKanExtensionObjIsoColimit_hom_assoc
    (Etale.forget S).op F.obj (op (Over.mk p))
    (CostructuredArrow.mk (neighborhood.lift U point).op), colimit.ι_desc]
  change s.toSmallEtalePoint.toPresheafFiber U _ F.obj =
    s.toSmallEtalePoint.toPresheafFiber U point F.obj ≫ 𝟙 _
  erw [hpoint, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Closed-point germ followed by normalized lift acts identically on Kan-model sections. -/
theorem StrictHenselianNeighborhood.stalkSectionsIso_inv_hom_id
    {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) (F : Sheaf S.smallEtaleTopology A) :
    stalkSectionsInv A neighborhood F ≫ stalkSectionsHom A neighborhood F = 𝟙 _ := by
  letI := sectionsExtensionExists A S
  letI : ∀ Y, HasColimit (CostructuredArrow.proj (Etale.forget S).op Y ⋙ F.obj) :=
    fun Y ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (Etale.forget S).op Y)) _
  apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
    (Etale.forget S).op F.obj (op (Over.mk p))).hom_ext'
  intro U lift
  let object : CostructuredArrow (Etale.forget S).op (op (Over.mk p)) :=
    CostructuredArrow.mk lift
  have hlift : lift.unop = neighborhood.lift U.unop
      (Over.homMk (neighborhood.closedPoint ≫ lift.unop.left)
        (sectionsToStalkCocone_over neighborhood object)) := by
    apply neighborhood.lift_unique
    rfl
  simp only [stalkSectionsInv, Category.assoc]
  erw [Functor.ι_leftKanExtensionObjIsoColimit_hom_assoc
    (Etale.forget S).op F.obj (op (Over.mk p)) object,
    colimit.ι_desc_assoc]
  change s.toSmallEtalePoint.toPresheafFiber U.unop _ F.obj ≫
    stalkSectionsHom A neighborhood F = _
  simp only [stalkSectionsHom,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc, Category.comp_id]
  erw [← hlift, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The normalized-lift comparison is natural in étale sheaves. -/
theorem StrictHenselianNeighborhood.stalkSectionsIso_naturality
    {S X : Scheme.{u}} {s : GeometricPoint S} {p : X ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s p) {F G : Sheaf S.smallEtaleTopology A}
    (morphism : F ⟶ G) :
    s.toSmallEtalePoint.sheafFiber.map morphism ≫ stalkSectionsHom A neighborhood G =
      stalkSectionsHom A neighborhood F ≫ (strictHenselianSections A p).map morphism := by
  letI := sectionsExtensionExists A S
  apply s.toSmallEtalePoint.presheafFiber_hom_ext
  intro U point
  change s.toSmallEtalePoint.toPresheafFiber U point F.obj ≫
      s.toSmallEtalePoint.presheafFiber.map morphism.hom ≫ stalkSectionsHom A neighborhood G = _
  rw [s.toSmallEtalePoint.toPresheafFiber_naturality_assoc]
  simp only [stalkSectionsHom, Category.assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc]
  have hunit := congr_app ((Etale.forget S).op.lanUnit.naturality morphism.hom) (op U)
  dsimp [Functor.lanUnit] at hunit
  rw [← Category.assoc, hunit, Category.assoc]
  exact congrArg (((Etale.forget S).op.leftKanExtensionUnit F.obj).app (op U) ≫ ·)
    (((Etale.forget S).op.lan.map morphism.hom).naturality
      (neighborhood.lift U point).op).symm

/-- Geometric stalks are canonically identified with Kan-model sections by normalized lifts. -/
def StrictHenselianNeighborhood.stalkSectionsIso {S X : Scheme.{u}}
    {s : GeometricPoint S} {p : X ⟶ S} (neighborhood : StrictHenselianNeighborhood s p) :
    s.toSmallEtalePoint.sheafFiber ≅ strictHenselianSections A p :=
  NatIso.ofComponents (fun F ↦ {
    hom := stalkSectionsHom A neighborhood F
    inv := stalkSectionsInv A neighborhood F
    hom_inv_id := neighborhood.stalkSectionsIso_hom_inv_id A F
    inv_hom_id := neighborhood.stalkSectionsIso_inv_hom_id A F })
    (fun morphism ↦ neighborhood.stalkSectionsIso_naturality A morphism)

/-- The stalk-to-sections identification sends a germ to pullback along its normalized lift. -/
theorem StrictHenselianNeighborhood.stalkSectionsIso_germ {S X : Scheme.{u}}
    {s : GeometricPoint S} {p : X ⟶ S} (neighborhood : StrictHenselianNeighborhood s p)
    (F : Sheaf S.smallEtaleTopology A) (U : S.Etale)
    (point : s.toSmallEtalePoint.fiber.obj U) :
    s.toSmallEtalePoint.toPresheafFiber U point F.obj ≫
        (neighborhood.stalkSectionsIso A).hom.app F =
      ((@Functor.leftKanExtensionUnit _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).app (op U) ≫
        ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map (neighborhood.lift U point).op := by
  change _ ≫ stalkSectionsHom A neighborhood F = _
  unfold stalkSectionsHom
  exact s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
    (fun U point ↦ ((@Functor.leftKanExtensionUnit _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).app (op U) ≫
      ((@Functor.leftKanExtension _ _ _ _ _ _ (Etale.forget S).op F.obj
      (sectionsExtensionExists A S F.obj))).map (neighborhood.lift U point).op)
    (fun _ _ morphism point ↦
      neighborhood.stalkSectionsIso_hom_compatible A F morphism point) U point

section GenuineSections

variable [HasProducts.{u} A]
variable [∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A]

/-- Small étale base change admits pointwise left Kan extensions of coefficient presheaves. -/
private abbrev pullbackExtensionExists {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : Y.Etaleᵒᵖ ⥤ A) : (smallEtalePullback f).op.HasLeftKanExtension P :=
  (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (smallEtalePullback f).op P (fun U ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := A)
        (CostructuredArrow (smallEtalePullback f).op U)) _)).hasInitial

/-- Evaluation at the identity object of the small étale site. -/
private def identitySections (X : Scheme.{u}) : Sheaf X.smallEtaleTopology A ⥤ A :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (CategoryTheory.evaluation X.Etaleᵒᵖ A).obj
      (op (MorphismProperty.Over.mk _ (𝟙 X) inferInstance))

/-- Genuine sections on a strict henselization evaluate the inverse-image sheaf at
the identity étale object. -/
def strictHenselianGlobalSections {S : Scheme.{u}} (s : GeometricPoint S) :
    Sheaf S.smallEtaleTopology A ⥤ A :=
  (@Functor.sheafPullback _ _ _ _ (smallEtalePullback (StrictHenselization.toScheme S s)) A inferInstance
      S.smallEtaleTopology (strictHenselizationAt S s).smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback (StrictHenselization.toScheme S s)) A inferInstance S.smallEtaleTopology
        (strictHenselizationAt S s).smallEtaleTopology inferInstance (pullbackExtensionExists A (StrictHenselization.toScheme S s))
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› (strictHenselizationAt S s))).isRightAdjoint)) ⋙
    identitySections A (strictHenselizationAt S s)

/-- The closed-point germ of a genuine strict-henselian section, transported to the
original geometric stalk. -/
private def globalToStalkApp {S : Scheme.{u}} (s : GeometricPoint S)
    (F : Sheaf S.smallEtaleTopology A) :
    (strictHenselianGlobalSections A s).obj F ⟶ s.toSmallEtalePoint.sheafFiber.obj F :=
  let structural := StrictHenselization.toScheme S s
  let geometric := @GeometricPoint.of (strictHenselizationAt S s) s.K inferInstance
    s.isAlgClosed (StrictHenselization.closedPoint s)
  let identityObject : (strictHenselizationAt S s).Etale :=
    MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let pulled := ((@Functor.sheafPullback _ _ _ _ (smallEtalePullback structural) A inferInstance
      S.smallEtaleTopology (strictHenselizationAt S s).smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback structural) A inferInstance S.smallEtaleTopology
        (strictHenselizationAt S s).smallEtaleTopology inferInstance (pullbackExtensionExists A structural)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› (strictHenselizationAt S s))).isRightAdjoint))).obj F
  let overIso : Over.mk (geometric.hom ≫ structural) ≅ Over.mk s.hom :=
    Over.isoMk (Iso.refl _)
      ((Category.id_comp s.hom).trans (StrictHenselization.closedPoint_over s).symm)
  let fiberTransport := Functor.whiskerLeft (Etale.forget S) (coyoneda.map overIso.inv.op)
  geometric.toSmallEtalePoint.toPresheafFiber identityObject
      (Over.homMk geometric.hom (Category.comp_id geometric.hom)) pulled.obj ≫
    (geometric.toSmallEtalePoint.sheafFiberComapIsoOfMorphismOfSites
      (J := S.smallEtaleTopology)
      (h_adj := (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback structural) A inferInstance S.smallEtaleTopology
        (strictHenselizationAt S s).smallEtaleTopology inferInstance (pullbackExtensionExists A structural)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› (strictHenselizationAt S s))).isRightAdjoint)
      (h_small := smallEtalePullback_fiber_initiallySmall structural s.K geometric.hom)
      (smallEtalePullback structural) A).inv.app F ≫
    (GrothendieckTopology.Point.Hom.sheafFiber
      ⟨smallEtaleInverseImage_comapFiberHom structural geometric⟩).app F ≫
    (GrothendieckTopology.Point.Hom.sheafFiber ⟨fiberTransport⟩).app F

set_option backward.isDefEq.respectTransparency false in
/-- Closed-point germs of genuine sections are natural in the sheaf. -/
theorem strictHenselianGlobalToStalk_naturality {S : Scheme.{u}} (s : GeometricPoint S)
    {F G : Sheaf S.smallEtaleTopology A} (morphism : F ⟶ G) :
    (strictHenselianGlobalSections A s).map morphism ≫ globalToStalkApp A s G =
      globalToStalkApp A s F ≫ s.toSmallEtalePoint.sheafFiber.map morphism := by
  let structural := StrictHenselization.toScheme S s
  let geometric := @GeometricPoint.of (strictHenselizationAt S s) s.K inferInstance
    s.isAlgClosed (StrictHenselization.closedPoint s)
  let identityObject : (strictHenselizationAt S s).Etale :=
    MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let overIso : Over.mk (geometric.hom ≫ structural) ≅ Over.mk s.hom :=
    Over.isoMk (Iso.refl _)
      ((Category.id_comp s.hom).trans (StrictHenselization.closedPoint_over s).symm)
  let fiberTransport := Functor.whiskerLeft (Etale.forget S) (coyoneda.map overIso.inv.op)
  let stalkComparison := geometric.toSmallEtalePoint.sheafFiberComapIsoOfMorphismOfSites
      (J := S.smallEtaleTopology)
      (h_adj := (@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback structural) A inferInstance S.smallEtaleTopology
        (strictHenselizationAt S s).smallEtaleTopology inferInstance (pullbackExtensionExists A structural)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› (strictHenselizationAt S s))).isRightAdjoint)
      (h_small := smallEtalePullback_fiber_initiallySmall structural s.K geometric.hom)
      (smallEtalePullback structural) A
  have h₁ := stalkComparison.inv.naturality morphism
  have h₂ := (GrothendieckTopology.Point.Hom.sheafFiber
    ⟨smallEtaleInverseImage_comapFiberHom structural geometric⟩ (A := A)).naturality morphism
  have h₃ := (GrothendieckTopology.Point.Hom.sheafFiber
    (⟨fiberTransport⟩ : s.toSmallEtalePoint ⟶
      (smallEtaleInverseImage_imagePoint structural geometric).toSmallEtalePoint)
    (A := A)).naturality morphism
  dsimp only [Functor.comp_map, GrothendieckTopology.Point.sheafFiber,
    ObjectProperty.ι_map] at h₁ h₂ h₃
  dsimp only [strictHenselianGlobalSections, identitySections, Functor.comp_map,
    globalToStalkApp, Category.assoc]
  dsimp [CategoryTheory.evaluation]
  rw [← GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  simp only [Category.assoc]
  erw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  rfl

/-- The natural closed-point germ transformation from genuine sections to geometric stalks. -/
def strictHenselianGlobalToStalk {S : Scheme.{u}} (s : GeometricPoint S) :
    strictHenselianGlobalSections A s ⟶ s.toSmallEtalePoint.sheafFiber where
  app := globalToStalkApp A s
  naturality := fun _ _ morphism ↦ strictHenselianGlobalToStalk_naturality A s morphism

/-- Closed-point germs identify genuine strict-henselian sections with geometric stalks. -/
theorem strictHenselianGlobalToStalk_isIso {S : Scheme.{u}} (s : GeometricPoint S) :
    IsIso (strictHenselianGlobalToStalk A s) := sorry

/-- Genuine inverse-image sections map naturally to their normalized-lift Kan model. -/
def strictHenselianGlobalToSections {S : Scheme.{u}} (s : GeometricPoint S) :
    strictHenselianGlobalSections A s ⟶
      strictHenselianSections A (StrictHenselization.toScheme S s) :=
  strictHenselianGlobalToStalk A s ≫ ((StrictHenselianNeighborhood.canonical s).stalkSectionsIso A).hom

/-- Pullback of genuine sections along an over-base comparison, formed from the
inverse-image adjunction unit and composition of inverse images. -/
private def globalSectionsPullbackApp {S : Scheme.{u}} (s t : GeometricPoint S)
    (comparison : strictHenselizationAt S t ⟶ strictHenselizationAt S s)
    (comparison_over : comparison ≫ StrictHenselization.toScheme S s =
      StrictHenselization.toScheme S t) (F : Sheaf S.smallEtaleTopology A) :
    (strictHenselianGlobalSections A s).obj F ⟶
      (strictHenselianGlobalSections A t).obj F :=
  let sourceMap := StrictHenselization.toScheme S s
  let targetMap := StrictHenselization.toScheme S t
  let sourceScheme := strictHenselizationAt S s
  let targetScheme := strictHenselizationAt S t
  let sourceIdentity : sourceScheme.Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let targetIdentity : targetScheme.Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let pulled := ((@Functor.sheafPullback _ _ _ _ (smallEtalePullback sourceMap) A inferInstance
      S.smallEtaleTopology sourceScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback sourceMap) A inferInstance S.smallEtaleTopology
        sourceScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A sourceMap)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› sourceScheme)).isRightAdjoint))).obj F
  let twicePulled := ((@Functor.sheafPullback _ _ _ _ (smallEtalePullback comparison) A inferInstance
      sourceScheme.smallEtaleTopology targetScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback comparison) A inferInstance sourceScheme.smallEtaleTopology
        targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A comparison)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint))).obj pulled
  let siteIso : smallEtalePullback sourceMap ⋙ smallEtalePullback comparison ≅
      smallEtalePullback (comparison ≫ sourceMap) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) comparison sourceMap).symm
  let compositionIso := Adjunction.leftAdjointCompIso
    ((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallEtalePullback sourceMap) A inferInstance
      S.smallEtaleTopology sourceScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback sourceMap) A inferInstance S.smallEtaleTopology
        sourceScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A sourceMap)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› sourceScheme)).isRightAdjoint)))
    ((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallEtalePullback comparison) A inferInstance
      sourceScheme.smallEtaleTopology targetScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback comparison) A inferInstance sourceScheme.smallEtaleTopology
        targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A comparison)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint)))
    ((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallEtalePullback (comparison ≫ sourceMap)) A inferInstance
      S.smallEtaleTopology targetScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback (comparison ≫ sourceMap)) A inferInstance S.smallEtaleTopology
        targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A (comparison ≫ sourceMap))
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint)))
    (Functor.sheafPushforwardContinuousComp' siteIso A S.smallEtaleTopology
      sourceScheme.smallEtaleTopology targetScheme.smallEtaleTopology)
  let overTransport := eqToIso (congrArg (fun structural : targetScheme ⟶ S ↦
    (@Functor.sheafPullback _ _ _ _ (smallEtalePullback structural) A inferInstance
      S.smallEtaleTopology targetScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback structural) A inferInstance S.smallEtaleTopology
        targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A structural)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint))) comparison_over)
  let identityLift : targetIdentity ⟶ (smallEtalePullback comparison).obj sourceIdentity :=
    MorphismProperty.Over.homMk
      (pullback.lift comparison (𝟙 targetScheme)
        ((Category.comp_id comparison).trans (Category.id_comp comparison).symm))
      (pullback.lift_snd comparison (𝟙 targetScheme)
        ((Category.comp_id comparison).trans (Category.id_comp comparison).symm))
  (((@Functor.sheafAdjunctionContinuous _ _ _ _ (smallEtalePullback comparison) A inferInstance
      sourceScheme.smallEtaleTopology targetScheme.smallEtaleTopology inferInstance
      ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
        (smallEtalePullback comparison) A inferInstance sourceScheme.smallEtaleTopology
        targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A comparison)
        (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint))).unit.app pulled).hom.app
      (op sourceIdentity) ≫
    (((smallEtalePullback comparison).sheafPushforwardContinuousCompSheafToPresheafIso A
      sourceScheme.smallEtaleTopology targetScheme.smallEtaleTopology).app twicePulled).hom.app
      (op sourceIdentity) ≫
    twicePulled.obj.map identityLift.op ≫
    ((compositionIso ≪≫ overTransport).hom.app F).hom.app (op targetIdentity)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of a sheaf-valued transformation, evaluated at a site object. -/
@[reassoc]
private theorem strictHenselianSheafComponent_naturality
    {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology D}
    {L R : C ⥤ Sheaf J A} (α : L ⟶ R) {X Y : C} (f : X ⟶ Y) (U : Dᵒᵖ) :
    (L.map f).hom.app U ≫ (α.app Y).hom.app U =
      (α.app X).hom.app U ≫ (R.map f).hom.app U := by
  exact congr_app (congrArg (fun g ↦ g.hom) (α.naturality f)) U

set_option backward.isDefEq.respectTransparency false in
/-- Genuine sections pullback is natural in the original étale sheaf. -/
theorem strictHenselianGlobalSectionsPullback_naturality {S : Scheme.{u}}
    (s t : GeometricPoint S)
    (comparison : strictHenselizationAt S t ⟶ strictHenselizationAt S s)
    (comparison_over : comparison ≫ StrictHenselization.toScheme S s =
      StrictHenselization.toScheme S t) {F G : Sheaf S.smallEtaleTopology A}
    (morphism : F ⟶ G) :
    (strictHenselianGlobalSections A s).map morphism ≫
        globalSectionsPullbackApp A s t comparison comparison_over G =
      globalSectionsPullbackApp A s t comparison comparison_over F ≫
        (strictHenselianGlobalSections A t).map morphism := by
  let sourceMap := StrictHenselization.toScheme S s
  let sourceScheme := strictHenselizationAt S s
  let targetScheme := strictHenselizationAt S t
  let sourceIdentity : sourceScheme.Etale := MorphismProperty.Over.mk _ (𝟙 _) inferInstance
  let sourcePullback := @Functor.sheafPullback _ _ _ _ (smallEtalePullback sourceMap) A
    inferInstance S.smallEtaleTopology sourceScheme.smallEtaleTopology inferInstance
    ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
      (smallEtalePullback sourceMap) A inferInstance S.smallEtaleTopology
      sourceScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A sourceMap)
      (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› sourceScheme)).isRightAdjoint)
  let comparisonAdjunction := @Functor.sheafAdjunctionContinuous _ _ _ _
    (smallEtalePullback comparison) A inferInstance sourceScheme.smallEtaleTopology
    targetScheme.smallEtaleTopology inferInstance
    ((@Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _
      (smallEtalePullback comparison) A inferInstance sourceScheme.smallEtaleTopology
      targetScheme.smallEtaleTopology inferInstance (pullbackExtensionExists A comparison)
      (‹∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology A› targetScheme)).isRightAdjoint)
  have hunit := strictHenselianSheafComponent_naturality A comparisonAdjunction.unit
    (sourcePullback.map morphism) (op sourceIdentity)
  dsimp [Functor.sheafPushforwardContinuous] at hunit
  dsimp only [strictHenselianGlobalSections, identitySections, Functor.comp_map,
    globalSectionsPullbackApp]
  dsimp [CategoryTheory.evaluation,
    Functor.sheafPushforwardContinuousCompSheafToPresheafIso]
  simp only [Category.assoc, strictHenselianSheafComponent_naturality_assoc,
    strictHenselianSheafComponent_naturality, NatTrans.naturality_assoc,
    NatTrans.naturality, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, Category.comp_id]
  simp only [← strictHenselianSheafComponent_naturality_assoc,
    ← strictHenselianSheafComponent_naturality, Category.assoc]
  erw [reassoc_of% hunit]
  dsimp [ObjectProperty.lift]
  erw [Category.id_comp, Category.id_comp] <;> rfl

/-- Pullback of genuine strict-henselian sections along an over-base comparison. -/
def strictHenselianGlobalSectionsPullback {S : Scheme.{u}} (s t : GeometricPoint S)
    (comparison : strictHenselizationAt S t ⟶ strictHenselizationAt S s)
    (comparison_over : comparison ≫ StrictHenselization.toScheme S s =
      StrictHenselization.toScheme S t) :
    strictHenselianGlobalSections A s ⟶ strictHenselianGlobalSections A t where
  app := globalSectionsPullbackApp A s t comparison comparison_over
  naturality := fun _ _ morphism ↦
    strictHenselianGlobalSectionsPullback_naturality A s t comparison comparison_over morphism

/-- The comparison between genuine and Kan-model sections intertwines their
independently constructed pullback maps. -/
theorem strictHenselianGlobalToSections_pullback {S : Scheme.{u}}
    (s t : GeometricPoint S)
    (comparison : strictHenselizationAt S t ⟶ strictHenselizationAt S s)
    (comparison_over : comparison ≫ StrictHenselization.toScheme S s =
      StrictHenselization.toScheme S t) :
    strictHenselianGlobalToSections A s ≫
        strictHenselianSectionsPullback A comparison comparison_over =
      strictHenselianGlobalSectionsPullback A s t comparison comparison_over ≫
        strictHenselianGlobalToSections A t := sorry

end GenuineSections

end AlgebraicGeometry.Scheme

end
