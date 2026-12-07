module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek

/-!
# Local construction of small-coefficient big étale sheafification

For `X : Over S`, restrict to the small étale site of `X.left` and sheafify there.
The value at the identity étale object is the value of the big sheafification at `X`.
The local sheafifications exist by mathlib's essentially small affine étale model;
no smallness assertion about `Over S` is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallSheafify

variable {S : Scheme.{u}}

/-- The local étale site over a big-site object, viewed over the fixed base. -/
abbrev inclusion (X : Over S) : X.left.Etale ⥤ Over S :=
  SmallToBig.relocalizationFunctor X.hom

/-- Restriction to the local small étale site. -/
abbrev restrict (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :=
  (inclusion X).op ⋙ P

/-- The identity étale object, specified without choosing a terminal object. -/
def identity (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

/-- Local sheafification, supplied by the proved affine étale comparison in mathlib. -/
def localSheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.left.smallEtaleTopology AddCommGrpCat.{u}).obj (restrict P X)

/-- Projection from an étale base change, regarded as a morphism over `S`. -/
def projection {X Y : Over S} (f : X ⟶ Y) (U : Y.left.Etale) :
    (inclusion X).obj ((smallEtalePullback f.left).obj U) ⟶ (inclusion Y).obj U :=
  Over.homMk (pullback.fst U.hom f.left) (by
    change pullback.fst U.hom f.left ≫ (U.hom ≫ Y.hom) =
      pullback.snd U.hom f.left ≫ X.hom
    rw [pullback.condition_assoc, Over.w f])

/-- Naturality of the pullback projection, before applying a presheaf. -/
theorem projection_naturality {X Y : Over S} (f : X ⟶ Y)
    {U V : Y.left.Etale} (g : U ⟶ V) :
    (inclusion X).map ((smallEtalePullback f.left).map g) ≫ projection f V =
      projection f U ≫ (inclusion Y).map g := by
  ext : 1
  change pullback.lift (pullback.fst U.hom f.left ≫ g.left)
    (pullback.snd U.hom f.left) _ ≫ pullback.fst V.hom f.left =
      pullback.fst U.hom f.left ≫ g.left
  exact pullback.lift_fst _ _ _

/-- Restriction along the cartesian projection, before sheafifying. -/
def projectionMap (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    restrict P Y ⟶ (smallEtalePullback f.left).op ⋙ restrict P X where
  app U := P.map (projection f U.unop).op
  naturality U V g := by
    change P.map ((inclusion Y).map g.unop).op ≫ P.map (projection f V.unop).op =
      P.map (projection f U.unop).op ≫
        P.map ((inclusion X).map ((smallEtalePullback f.left).map g.unop)).op
    simpa only [op_comp, Functor.map_comp] using
      congrArg (fun k => P.map k.op) (projection_naturality f g.unop).symm

/-- The restriction of the local unit along a base change. -/
def changeUnitApp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) (U : Y.left.Etaleᵒᵖ) :
    (restrict P Y).obj U ⟶
      ((smallEtalePullback f.left).op ⋙ (localSheaf P X).obj).obj U :=
  P.map (projection f U.unop).op ≫
    (toSheafify X.left.smallEtaleTopology (restrict P X)).app
      ((smallEtalePullback f.left).op.obj U)

/-- Naturality of the base-change map into the local sheafification. -/
theorem changeUnitApp_naturality (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) {U V : Y.left.Etaleᵒᵖ} (g : U ⟶ V) :
    (restrict P Y).map g ≫ changeUnitApp P f V =
      changeUnitApp P f U ≫
        ((smallEtalePullback f.left).op ⋙ (localSheaf P X).obj).map g := by
  let η := toSheafify X.left.smallEtaleTopology (restrict P X)
  have hproj := congrArg (fun k => P.map k.op) (projection_naturality f g.unop).symm
  simp only [op_comp, Functor.map_comp] at hproj
  change P.map ((inclusion Y).map g.unop).op ≫
      (P.map (projection f V.unop).op ≫ η.app _) =
    P.map (projection f U.unop).op ≫
      (η.app _ ≫ (sheafify X.left.smallEtaleTopology (restrict P X)).map
        ((smallEtalePullback f.left).op.map g))
  rw [← Category.assoc, hproj, Category.assoc]
  exact congrArg (fun k => P.map (projection f U.unop).op ≫ k)
    (η.naturality ((smallEtalePullback f.left).op.map g))

/-- The base-change map before applying the local universal property. -/
def changeUnit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    restrict P Y ⟶ (smallEtalePullback f.left).op ⋙ (localSheaf P X).obj where
  app := changeUnitApp P f
  naturality _ _ g := changeUnitApp_naturality P f g

/-- The canonical map of local sheafifications induced by base change. -/
def change (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) {X Y : Over S} (f : X ⟶ Y) :
    (localSheaf P Y).obj ⟶ (smallEtalePullback f.left).op ⋙ (localSheaf P X).obj :=
  sheafifyLift Y.left.smallEtaleTopology (changeUnit P f)
    (((smallEtalePullback f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.left.smallEtaleTopology X.left.smallEtaleTopology).obj (localSheaf P X)).property

/-- The base-change comparison extends the presheaf-level comparison. -/
@[simp]
theorem change_unit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    toSheafify Y.left.smallEtaleTopology (restrict P Y) ≫ change P f =
      changeUnit P f :=
  toSheafify_sheafifyLift _ _ _

/-- Base change commutes with maps of the original presheaves. -/
theorem change_map {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    {X Y : Over S} (f : X ⟶ Y) :
    change P f ≫ Functor.whiskerLeft (smallEtalePullback f.left).op
        (sheafifyMap X.left.smallEtaleTopology (Functor.whiskerLeft (inclusion X).op α)) =
      sheafifyMap Y.left.smallEtaleTopology (Functor.whiskerLeft (inclusion Y).op α) ≫
        change Q f := by
  apply sheafify_hom_ext _ _ _
    (((smallEtalePullback f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.left.smallEtaleTopology X.left.smallEtaleTopology).obj (localSheaf Q X)).property
  rw [← Category.assoc, change_unit, ← Category.assoc,
    ← toSheafify_naturality, Category.assoc, change_unit]
  apply NatTrans.ext
  funext U
  change (P.map (projection f U.unop).op ≫ _) ≫ _ =
    α.app _ ≫ (Q.map (projection f U.unop).op ≫ _)
  dsimp only [Functor.whiskerLeft]
  rw [Category.assoc, ← NatTrans.comp_app, ← toSheafify_naturality]
  change P.map (projection f U.unop).op ≫ (α.app _ ≫ _) =
    α.app _ ≫ (Q.map (projection f U.unop).op ≫ _)
  rw [← Category.assoc, α.naturality, Category.assoc]

/-- The canonical section of the base change of the identity étale object. -/
def identitySection {X Y : Over S} (f : X ⟶ Y) :
    identity X.left ⟶ (smallEtalePullback f.left).obj (identity Y.left) :=
  MorphismProperty.Over.homMk (pullback.lift f.left (𝟙 X.left) (by
      change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (by apply pullback.lift_snd)

/-- The carrier at an object of the big site. -/
def obj (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) : AddCommGrpCat.{u} :=
  (localSheaf P X).obj.obj (op (identity X.left))

/-- Restriction maps: local universal property, followed by the identity section. -/
def res (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) {X Y : Over S} (f : X ⟶ Y) :
    obj P Y ⟶ obj P X :=
  (change P f).app (op (identity Y.left)) ≫
    (localSheaf P X).obj.map (identitySection f).op

/-- The projection identifies base change along an identity with the original object. -/
def pullbackIdentityHom (X : Scheme.{u}) : smallEtalePullback (𝟙 X) ⟶ 𝟭 X.Etale where
  app U := MorphismProperty.Over.homMk (pullback.fst U.hom (𝟙 X)) (by
    simpa using (pullback.condition (f := U.hom) (g := 𝟙 X)))
  naturality U V g := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g.left
    exact pullback.lift_fst _ _ _

/-- Along an identity, the local comparison is the map induced by its projection. -/
theorem change_id (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    change P (𝟙 X) =
      Functor.whiskerRight (NatTrans.op (pullbackIdentityHom X.left)) (localSheaf P X).obj := by
  apply sheafify_hom_ext _ _ _
    (((smallEtalePullback (𝟙 X.left)).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.left.smallEtaleTopology X.left.smallEtaleTopology).obj (localSheaf P X)).property
  rw [change_unit]
  apply NatTrans.ext
  funext U
  exact (toSheafify X.left.smallEtaleTopology (restrict P X)).naturality
    ((pullbackIdentityHom X.left).app U.unop).op

/-- Identity law for the explicitly defined restriction maps. -/
theorem res_id (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    res P (𝟙 X) = 𝟙 (obj P X) := by
  dsimp only [res]
  rw [change_id]
  change (localSheaf P X).obj.map ((pullbackIdentityHom X.left).app (identity X.left)).op ≫
    (localSheaf P X).obj.map (identitySection (𝟙 X)).op = 𝟙 _
  rw [← Functor.map_comp, ← op_comp]
  have h : identitySection (𝟙 X) ≫
      (pullbackIdentityHom X.left).app (identity X.left) = 𝟙 (identity X.left) := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 X.left
    exact pullback.lift_fst _ _ _
  rw [h, op_id]
  exact (localSheaf P X).obj.map_id _

/-- The comparison from two successive cartesian base changes to one base change. -/
def pullbackCompHom {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtalePullback g.left ⋙ smallEtalePullback f.left ⟶
      smallEtalePullback (f ≫ g).left :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f.left g.left).inv

/-- The projections of successive base changes agree with the direct projection. -/
theorem pullbackCompHom_projection {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.left.Etale) :
    (inclusion X).map ((pullbackCompHom f g).app U) ≫ projection (f ≫ g) U =
      projection f ((smallEtalePullback g.left).obj U) ≫ projection g U := by
  ext : 1
  simp [pullbackCompHom, MorphismProperty.Over.pullbackComp, projection] <;> rfl

/-- Two local base-change comparisons give the comparison for the composite. -/
theorem change_comp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    change P (f ≫ g) ≫
        Functor.whiskerRight (NatTrans.op (pullbackCompHom f g)) (localSheaf P X).obj =
      change P g ≫ Functor.whiskerLeft (smallEtalePullback g.left).op (change P f) := by
  apply sheafify_hom_ext _ _ _
    (((smallEtalePullback g.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      Z.left.smallEtaleTopology Y.left.smallEtaleTopology).obj
        (((smallEtalePullback f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
          Y.left.smallEtaleTopology X.left.smallEtaleTopology).obj (localSheaf P X))).property
  rw [← Category.assoc, change_unit, ← Category.assoc, change_unit]
  apply NatTrans.ext
  funext U
  change (P.map (projection (f ≫ g) U.unop).op ≫ _) ≫
      (localSheaf P X).obj.map ((pullbackCompHom f g).app U.unop).op =
    (P.map (projection g U.unop).op ≫ _) ≫ (change P f).app _
  rw [Category.assoc]
  erw [← (toSheafify X.left.smallEtaleTopology (restrict P X)).naturality
    ((pullbackCompHom f g).app U.unop).op]
  have h := congrArg (fun t => t.app ((smallEtalePullback g.left).op.obj U)) (change_unit P f)
  dsimp only [NatTrans.comp_app] at h
  erw [Category.assoc, h]
  change P.map (projection (f ≫ g) U.unop).op ≫
      (P.map ((inclusion X).map ((pullbackCompHom f g).app U.unop)).op ≫ _) =
    P.map (projection g U.unop).op ≫
      (P.map (projection f ((smallEtalePullback g.left).obj U.unop)).op ≫ _)
  simp only [← Category.assoc, ← P.map_comp, ← op_comp]
  rw [pullbackCompHom_projection]
  rfl

/-- The identity sections are compatible with successive cartesian base changes. -/
theorem identitySection_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    identitySection f ≫ (smallEtalePullback f.left).map (identitySection g) ≫
        (pullbackCompHom f g).app (identity Z.left) = identitySection (f ≫ g) := by
  apply MorphismProperty.Over.Hom.ext
  change (identitySection f).left ≫
      ((smallEtalePullback f.left).map (identitySection g)).left ≫
        ((pullbackCompHom f g).app (identity Z.left)).left =
      (identitySection (f ≫ g)).left
  apply pullback.hom_ext <;>
    simp [identitySection, pullbackCompHom, smallEtalePullback,
      MorphismProperty.Over.pullbackComp, MorphismProperty.Over.pullback,
      MorphismProperty.Over.homMk, MorphismProperty.Over.isoMk, Category.assoc]
  · erw [pullback.lift_fst_assoc]
    simp only [Category.assoc]
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  · erw [pullback.lift_snd, pullback.lift_snd]

/-- Composition law for the explicitly defined restriction maps. -/
theorem res_comp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    res P (f ≫ g) = res P g ≫ res P f := by
  dsimp only [res]
  rw [Category.assoc, ← Category.assoc
    ((localSheaf P Y).obj.map (identitySection g).op) _ _,
    (change P f).naturality (identitySection g).op]
  simp only [Category.assoc]
  rw [← Category.assoc ((change P g).app _) _ _]
  have h := congrArg (fun t => t.app (op (identity Z.left))) (change_comp P f g)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft, Functor.whiskerRight] at h
  erw [← h]
  simp only [Category.assoc, Functor.comp_map, Functor.op_map, ← Functor.map_comp, ← op_comp]
  simp only [NatTrans.op_app, Quiver.Hom.unop_op, ← op_comp, Category.assoc,
    identitySection_comp]

/-- The big presheaf constructed from small local sheafifications. -/
def presheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := obj P X.unop
  map f := res P f.unop
  map_id X := res_id P X.unop
  map_comp f g := res_comp P g.unop f.unop

/-- Local étale sheafification satisfies descent for big étale coverings. -/
theorem presheaf_isSheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (S.overGrothendieckTopology @Etale) (presheaf P) := by
  sorry

/-- The small-coefficient big étale sheaf associated to a presheaf. -/
def sheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  ⟨presheaf P, presheaf_isSheaf P⟩

/-- Functoriality in the original presheaf, evaluated at the identity local object. -/
def mapApp {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q) (X : Over S) :
    obj P X ⟶ obj Q X :=
  (sheafifyMap X.left.smallEtaleTopology (Functor.whiskerLeft (inclusion X).op α)).app
    (op (identity X.left))

/-- Naturality of maps between the constructed big presheaves. -/
theorem mapApp_naturality {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    {X Y : Over S} (f : X ⟶ Y) :
    res P f ≫ mapApp α X = mapApp α Y ≫ res Q f := by
  dsimp only [res, mapApp, localSheaf, obj]
  rw [Category.assoc, (sheafifyMap X.left.smallEtaleTopology
    (Functor.whiskerLeft (inclusion X).op α)).naturality (identitySection f).op,
    ← Category.assoc]
  have h := congrArg (fun t => t.app (op (identity Y.left))) (change_map α f)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft] at h
  erw [h]
  rfl

/-- The functor on presheaves given by the local construction. -/
def functor : ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} where
  obj := sheaf
  map α := ⟨{ app := fun X => mapApp α X.unop
              naturality := fun _ _ f => mapApp_naturality α f.unop }⟩
  map_id P := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    change mapApp (𝟙 P) X.unop = 𝟙 _
    simp [mapApp, obj, localSheaf]
  map_comp α β := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    change mapApp (α ≫ β) X.unop = mapApp α X.unop ≫ mapApp β X.unop
    simp [mapApp, obj, localSheaf]

/-- The identity local object and the original big object have the same underlying scheme. -/
def identityIso (X : Over S) : (inclusion X).obj (identity X.left) ≅ X :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 X.left ≫ X.hom = (𝟙 X.left) ≫ X.hom
    rfl)

/-- The identity sections identify the base-change projection with the original arrow. -/
theorem identitySection_projection {X Y : Over S} (f : X ⟶ Y) :
    (inclusion X).map (identitySection f) ≫ projection f (identity Y.left) ≫
        (identityIso Y).hom = (identityIso X).hom ≫ f := by
  ext : 1
  change pullback.lift f.left (𝟙 X.left) _ ≫ pullback.fst _ _ ≫ 𝟙 Y.left =
    𝟙 X.left ≫ f.left
  simp

/-- The unit, specified objectwise by the local sheafification unit. -/
def unitApp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    P.obj (op X) ⟶ obj P X :=
  P.map (identityIso X).hom.op ≫
    (toSheafify X.left.smallEtaleTopology (restrict P X)).app (op (identity X.left))

/-- Naturality of the local sheafification unit on the big site. -/
theorem unitApp_naturality (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    P.map f.op ≫ unitApp P X = unitApp P Y ≫ res P f := by
  dsimp only [unitApp, res, localSheaf, obj]
  rw [Category.assoc, ← Category.assoc
    ((toSheafify Y.left.smallEtaleTopology (restrict P Y)).app _) _ _,
    ← NatTrans.comp_app, change_unit]
  change P.map f.op ≫ (P.map (identityIso X).hom.op ≫ _) =
    P.map (identityIso Y).hom.op ≫
      ((P.map (projection f (identity Y.left)).op ≫ _) ≫ _)
  erw [Category.assoc, ← (toSheafify X.left.smallEtaleTopology
    (restrict P X)).naturality (identitySection f).op]
  simp only [restrict, Functor.comp_map, Functor.op_map]
  simp only [← Category.assoc, ← P.map_comp, ← op_comp]
  erw [Category.assoc, identitySection_projection]

/-- The canonical presheaf morphism into the explicit big sheafification. -/
def unit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) : P ⟶ presheaf P where
  app X := unitApp P X.unop
  naturality _ _ f := unitApp_naturality P f.unop

/-- The local universal lift as a natural transformation on the small site. -/
def localLift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) (X : Over S) : (localSheaf P X).obj ⟶ restrict F.obj X :=
  sheafifyLift X.left.smallEtaleTopology (Functor.whiskerLeft (inclusion X).op α)
    (((inclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.left.smallEtaleTopology (S.overGrothendieckTopology @Etale)).obj F).property

/-- The local lift commutes with the specified base-change projections. -/
theorem change_lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) {X Y : Over S} (f : X ⟶ Y) :
    change P f ≫ Functor.whiskerLeft (smallEtalePullback f.left).op (localLift F α X) =
      localLift F α Y ≫ projectionMap F.obj f := by
  apply sheafify_hom_ext _ _ _
    (((smallEtalePullback f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.left.smallEtaleTopology X.left.smallEtaleTopology).obj
        (((inclusion X).sheafPushforwardContinuous AddCommGrpCat.{u}
          X.left.smallEtaleTopology (S.overGrothendieckTopology @Etale)).obj F)).property
  rw [← Category.assoc, change_unit, ← Category.assoc]
  dsimp only [localLift]
  rw [toSheafify_sheafifyLift]
  apply NatTrans.ext
  funext U
  change (P.map (projection f U.unop).op ≫ _) ≫ _ =
    α.app _ ≫ F.obj.map (projection f U.unop).op
  dsimp only [Functor.whiskerLeft]
  rw [Category.assoc, ← NatTrans.comp_app, toSheafify_sheafifyLift]
  exact α.naturality (projection f U.unop).op

/-- The universal lift, computed by the existing local sheafification adjunction. -/
def liftApp {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) (X : Over S) : obj P X ⟶ F.obj.obj (op X) :=
  (localLift F α X).app (op (identity X.left)) ≫ F.obj.map (identityIso X).inv.op

/-- Naturality of the explicitly computed universal lift. -/
theorem liftApp_naturality {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) {X Y : Over S} (f : X ⟶ Y) :
    res P f ≫ liftApp F α X = liftApp F α Y ≫ F.obj.map f.op := by
  dsimp only [res, liftApp]
  rw [Category.assoc, ← Category.assoc
    ((localSheaf P X).obj.map (identitySection f).op) _ _,
    (localLift F α X).naturality (identitySection f).op]
  simp only [Category.assoc]
  rw [← Category.assoc ((change P f).app _) _ _]
  have h := congrArg (fun t => t.app (op (identity Y.left))) (change_lift F α f)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft] at h
  erw [h]
  change ((localLift F α Y).app _ ≫ F.obj.map (projection f (identity Y.left)).op) ≫
      (F.obj.map ((inclusion X).map (identitySection f)).op ≫
        F.obj.map (identityIso X).inv.op) =
    ((localLift F α Y).app _ ≫ F.obj.map (identityIso Y).inv.op) ≫ F.obj.map f.op
  simp only [Category.assoc, ← F.obj.map_comp, ← op_comp]
  have hg : (identityIso X).inv ≫ (inclusion X).map (identitySection f) ≫
      projection f (identity Y.left) = f ≫ (identityIso Y).inv := by
    ext : 1
    change 𝟙 X.left ≫ pullback.lift f.left (𝟙 X.left) _ ≫ pullback.fst _ _ =
      f.left ≫ 𝟙 Y.left
    simp
  erw [hg]


/-- The universal lift to a big étale sheaf. -/
def lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) (α : P ⟶ F.obj) :
    sheaf P ⟶ F :=
  ⟨{ app := fun X => liftApp F α X.unop
     naturality := fun _ _ f => liftApp_naturality F α f.unop }⟩

/-- The lift extends the original presheaf morphism. -/
theorem unit_lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) (α : P ⟶ F.obj) :
    unit P ≫ (lift F α).hom = α := by
  apply NatTrans.ext
  funext X
  change unitApp P X.unop ≫ liftApp F α X.unop = α.app X
  dsimp only [unitApp, liftApp, localLift]
  simp only [Category.assoc]
  rw [← Category.assoc ((toSheafify X.unop.left.smallEtaleTopology
    (restrict P X.unop)).app (op (identity X.unop.left))) _ _]
  rw [← NatTrans.comp_app, toSheafify_sheafifyLift]
  change P.map (identityIso X.unop).hom.op ≫
    (α.app (op ((inclusion X.unop).obj (identity X.unop.left))) ≫
      F.obj.map (identityIso X.unop).inv.op) = α.app X
  rw [← Category.assoc, α.naturality, Category.assoc, ← F.obj.map_comp]
  simp

/-- Uniqueness of the universal lift. -/
theorem lift_unit {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) (β : sheaf P ⟶ F) :
    lift F (unit P ≫ β.hom) = β := by
  sorry

/-- Naturality of the local universal lift in the presheaf. -/
theorem lift_map {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) (β : Q ⟶ F.obj) :
    lift F (α ≫ β) = functor.map α ≫ lift F β := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  change liftApp F (α ≫ β) X.unop = mapApp α X.unop ≫ liftApp F β X.unop
  dsimp only [liftApp, localLift, mapApp]
  rw [← Category.assoc, ← NatTrans.comp_app, sheafifyMap_sheafifyLift]
  rfl

/-- The actual local construction, with its explicit lift, is left adjoint to inclusion. -/
def adjunction : functor (S := S) ⊣
    sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P F =>
        { toFun := fun β => unit P ≫ β.hom
          invFun := lift F
          left_inv := lift_unit F
          right_inv := unit_lift F }
      homEquiv_naturality_left_symm := fun α β => lift_map α _ β
      homEquiv_naturality_right := fun β γ => by
        change unit _ ≫ (β ≫ γ).hom = (unit _ ≫ β.hom) ≫ γ.hom
        exact (Category.assoc _ _ _).symm }

/-- Left exactness of the local construction (local sheafification and evaluation are
left exact, and finite limits of big sheaves are computed on underlying presheaves). -/
theorem functor_preservesFiniteLimits : PreservesFiniteLimits (functor (S := S)) := by
  letI : PreservesFiniteLimits (functor (S := S) ⋙
      sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) := by
    apply preservesFiniteLimits_of_evaluation
    intro X
    change PreservesFiniteLimits
      ((Functor.whiskeringLeft X.unop.left.Etaleᵒᵖ (Over S)ᵒᵖ AddCommGrpCat.{u}).obj
          (inclusion X.unop).op ⋙
        presheafToSheaf X.unop.left.smallEtaleTopology AddCommGrpCat.{u} ⋙
        sheafToPresheaf X.unop.left.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation X.unop.left.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op (identity X.unop.left)))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (functor (S := S))
    (sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})

attribute [instance] functor_preservesFiniteLimits

/-- Additivity of the specified reflector follows from its preservation of products. -/
instance functor_additive : (functor (S := S)).Additive := by
  letI := (adjunction (S := S)).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (functor (S := S))
  exact (functor (S := S)).additive_of_preservesBinaryBiproducts

/-- The counit belongs to the specified reflector, with fully faithful inclusion. -/
theorem adjunction_counit_isIso : IsIso (adjunction (S := S)).counit := by
  infer_instance

/-- Abelian structure obtained from the specified local reflector and its adjunction.
The only inverse used is the unique inverse of its canonical counit. -/
noncomputable instance bigSheafAbelian :
    Abelian (Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) :=
  abelianOfAdjunction _ (functor (S := S))
    (asIso (adjunction (S := S)).counit) adjunction

/-- The existence certificate for the specified local construction.
This is deliberately a theorem, not an instance: data use `functor` and `adjunction`
directly, so no reflector is selected from the remaining descent and uniqueness obligations. -/
theorem hasSheafify : HasSheafify (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} := by
  letI := functor_preservesFiniteLimits (S := S)
  exact HasSheafify.mk' _ _ adjunction

/-- The essentially small affine étale model, viewed in the big site. -/
abbrev affineInclusion (S : Scheme.{u}) : S.AffineEtale ⥤ Over S :=
  AffineEtale.Spec S ⋙ SmallToBig.relocalizationFunctor (𝟙 S)

instance affineInclusion_isContinuous (S : Scheme.{u}) :
    (affineInclusion S).IsContinuous (AffineEtale.topology S)
      (S.overGrothendieckTopology @Etale) :=
  Functor.isContinuous_comp (AffineEtale.Spec S)
    (SmallToBig.relocalizationFunctor (𝟙 S)) (AffineEtale.topology S)
    S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- The affine model has actual pointwise Kan colimits at small coefficients.
Only its source and the relevant comma categories are essentially small. -/
instance affineInclusion_op_hasPointwiseLeftKanExtension (S : Scheme.{u})
    (P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (affineInclusion S).op.HasPointwiseLeftKanExtension P := by
  intro X
  letI : HasColimitsOfShape (CostructuredArrow (affineInclusion S).op X)
      AddCommGrpCat.{u} := hasColimitsOfShape_of_essentiallySmall _ _
  infer_instance

/-- Left Kan data are obtained from the preceding pointwise colimit construction. -/
instance affineInclusion_op_hasLeftKanExtension (S : Scheme.{u})
    (P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (affineInclusion S).op.HasLeftKanExtension P :=
  Functor.HasLeftKanExtension.mk
    ((affineInclusion S).op.pointwiseLeftKanExtension P)
    ((affineInclusion S).op.pointwiseLeftKanExtensionUnit P)

/-- Lift a finite connected small-site limit through its canonical affine `isoSpec`.
Only the diagram objects are affine; the base scheme is arbitrary. -/
@[implicit_reducible]
def affineSpec_createsFiniteConnectedLimit (S : Scheme.{u}) {J : Type}
    [SmallCategory J] [FinCategory J]
    [IsConnected J] (D : J ⥤ S.AffineEtale) :
    CreatesLimit D (Scheme.AffineEtale.Spec S) := by
  let E := limit (D ⋙ Scheme.AffineEtale.Spec S)
  let G : S.Etale ⥤ Scheme.{u} :=
    Scheme.Etale.forget S ⋙ Over.forget S
  letI : PreservesLimitsOfShape J G := by
    dsimp only [G]
    infer_instance
  letI : ∀ j, IsAffine (((D ⋙ Scheme.AffineEtale.Spec S) ⋙ G).obj j) :=
    fun j => by change IsAffine (Scheme.Spec.obj _); infer_instance
  letI : IsAffine E.left := Scheme.isAffine_of_isLimit
    (G.mapCone (limit.cone (D ⋙ Scheme.AffineEtale.Spec S)))
    (isLimitOfPreserves G (limit.isLimit (D ⋙ Scheme.AffineEtale.Spec S)))
  letI : Etale E.hom := E.prop
  let A : S.AffineEtale := Scheme.AffineEtale.mk ((Scheme.isoSpec E.left).inv ≫ E.hom)
  exact createsLimitOfFullyFaithfulOfIso A
    (MorphismProperty.Over.isoMk (Scheme.isoSpec E.left).symm (by change _ ≫ E.hom = _ ≫ E.hom; rfl))

/-- The affine étale model has finite connected limits, even for a non-affine base. -/
instance affineEtale_hasFiniteConnectedLimits (S : Scheme.{u}) :
    HasFiniteConnectedLimits S.AffineEtale where
  out J _ _ _ := by
    letI : CreatesLimitsOfShape J (Scheme.AffineEtale.Spec S) :=
      { CreatesLimit := fun {D} => affineSpec_createsFiniteConnectedLimit S D }
    exact { has_limit := fun D => hasLimit_of_created D (Scheme.AffineEtale.Spec S) }

/-- The affine comparison preserves finite connected limits. -/
instance affineSpec_preservesFiniteConnectedLimits (S : Scheme.{u}) :
    PreservesFiniteConnectedLimits (Scheme.AffineEtale.Spec S) where
  out J _ _ _ := by
    letI : CreatesLimitsOfShape J (Scheme.AffineEtale.Spec S) :=
      { CreatesLimit := fun {D} => affineSpec_createsFiniteConnectedLimit S D }
    infer_instance

/-- Affine étale objects over `S`, pulled back to the local small site of `X`. -/
abbrev localAffine (S : Scheme.{u}) (X : Over S) : S.AffineEtale ⥤ X.left.Etale :=
  Scheme.AffineEtale.Spec S ⋙ Scheme.smallEtalePullback X.hom

/-- The cartesian projections give the square comparing global and local affine Kan extensions. -/
def localAffineSquare (S : Scheme.{u}) (X : Over S) :
    TwoSquare (𝟭 S.AffineEtaleᵒᵖ) (localAffine S X).op
      (affineInclusion S).op (inclusion X).op where
  app A := (projection (Over.homMk X.hom : X ⟶ Over.mk (𝟙 S))
    ((Scheme.AffineEtale.Spec S).obj A.unop)).op
  naturality A B f := by
    apply Quiver.Hom.unop_inj
    exact (projection_naturality (Over.homMk X.hom : X ⟶ Over.mk (𝟙 S))
      ((Scheme.AffineEtale.Spec S).map f.unop)).symm

instance localAffineSquare_comma_faithful (S : Scheme.{u}) (X : Over S) (U : X.left.Etaleᵒᵖ) :
    ((localAffineSquare S X).costructuredArrowRightwards U).Faithful where
  map_injective h := by
    apply CostructuredArrow.hom_ext
    exact congrArg (fun f => f.left) h

instance localAffineSquare_comma_full (S : Scheme.{u}) (X : Over S) (U : X.left.Etaleᵒᵖ) :
    ((localAffineSquare S X).costructuredArrowRightwards U).Full where
  map_surjective {A B} f := by
    have h := congrArg (fun k => k.unop.left) (CostructuredArrow.w f)
    change (B.hom.unop.left ≫
      pullback.fst ((Scheme.AffineEtale.Spec S).obj B.left.unop).hom X.hom) ≫
        ((Scheme.AffineEtale.Spec S).map f.left.unop).left =
      A.hom.unop.left ≫
        pullback.fst ((Scheme.AffineEtale.Spec S).obj A.left.unop).hom X.hom at h
    refine ⟨CostructuredArrow.homMk f.left ?_, ?_⟩
    · apply Quiver.Hom.unop_inj
      apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext
      · change (B.hom.unop.left ≫ pullback.lift
          (pullback.fst ((Scheme.AffineEtale.Spec S).obj B.left.unop).hom X.hom ≫
            ((Scheme.AffineEtale.Spec S).map f.left.unop).left)
          (pullback.snd ((Scheme.AffineEtale.Spec S).obj B.left.unop).hom X.hom) _) ≫
            pullback.fst ((Scheme.AffineEtale.Spec S).obj A.left.unop).hom X.hom = _
        rw [Category.assoc, pullback.lift_fst]
        simpa only [Category.assoc] using h
      · exact (MorphismProperty.Over.w
          (B.hom.unop ≫ (localAffine S X).map f.left.unop)).trans
            (MorphismProperty.Over.w A.hom.unop).symm
    · apply CostructuredArrow.hom_ext
      rfl

instance localAffineSquare_comma_essSurj (S : Scheme.{u}) (X : Over S) (U : X.left.Etaleᵒᵖ) :
    ((localAffineSquare S X).costructuredArrowRightwards U).EssSurj where
  mem_essImage A := by
    let a : U.unop ⟶ (localAffine S X).obj A.left.unop :=
      MorphismProperty.Over.homMk
        (pullback.lift A.hom.unop.left U.unop.hom (by
          have h := Over.w A.hom.unop
          change A.hom.unop.left ≫
            (((Scheme.AffineEtale.Spec S).obj A.left.unop).hom ≫ 𝟙 S) =
              U.unop.hom ≫ X.hom at h
          exact (congrArg (fun t => A.hom.unop.left ≫ t)
            (Category.comp_id (((Scheme.AffineEtale.Spec S).obj A.left.unop).hom))).symm.trans h)) (by apply pullback.lift_snd)
    refine ⟨CostructuredArrow.mk a.op, ⟨CostructuredArrow.isoMk (Iso.refl A.left) ?_⟩⟩
    change (affineInclusion S).op.map (𝟙 A.left) ≫ A.hom =
      (projection (Over.homMk X.hom : X ⟶ Over.mk (𝟙 S))
        ((Scheme.AffineEtale.Spec S).obj A.left.unop)).op ≫ (inclusion X).op.map a.op
    erw [CategoryTheory.Functor.map_id, Category.id_comp]
    apply Quiver.Hom.unop_inj
    ext : 1
    change A.hom.unop.left = a.left ≫
      pullback.fst ((Scheme.AffineEtale.Spec S).obj A.left.unop).hom X.hom
    exact (pullback.lift_fst _ _ _).symm

/-- Every local Kan index is the unique pullback lift of its global index.
The comparison of comma categories is an equivalence, hence is final. -/
instance localAffineSquare_guitartExact (S : Scheme.{u}) (X : Over S) :
    (localAffineSquare S X).GuitartExact := by
  rw [TwoSquare.guitartExact_iff_final]
  intro U
  letI : ((localAffineSquare S X).costructuredArrowRightwards U).IsEquivalence :=
    {}
  infer_instance

instance localAffine_isContinuous (S : Scheme.{u}) (X : Over S) :
    (localAffine S X).IsContinuous (Scheme.AffineEtale.topology S) X.left.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ (Scheme.AffineEtale.topology S)
    S.smallEtaleTopology X.left.smallEtaleTopology

instance localAffine_op_hasPointwiseLeftKanExtension (S : Scheme.{u}) (X : Over S)
    (P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (localAffine S X).op.HasPointwiseLeftKanExtension P := by
  intro U
  letI : HasColimitsOfShape (CostructuredArrow (localAffine S X).op U) AddCommGrpCat.{u} :=
    hasColimitsOfShape_of_essentiallySmall _ _
  infer_instance

instance localAffine_op_hasLeftKanExtension (S : Scheme.{u}) (X : Over S)
    (P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (localAffine S X).op.HasLeftKanExtension P :=
  Functor.HasLeftKanExtension.mk ((localAffine S X).op.pointwiseLeftKanExtension P)
    ((localAffine S X).op.pointwiseLeftKanExtensionUnit P)

/-- Abelian lower shriek from the affine model is left exact on each local small site.
This uses finite connected limits and pointwise Kan colimits, with no whole-small-site Lan. -/
theorem localAffinePullback_preservesFiniteLimits (S : Scheme.{u}) (X : Over S) :
    PreservesFiniteLimits (Functor.sheafPullbackConstruction.sheafPullback
      (localAffine S X) AddCommGrpCat.{u} (Scheme.AffineEtale.topology S)
      X.left.smallEtaleTopology) := by
  letI : PreservesFiniteLimits (Scheme.smallEtalePullback X.hom) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ X.hom))
  letI : PreservesFiniteConnectedLimits (localAffine S X) := by
    dsimp only [localAffine]
    infer_instance
  letI : PreservesFiniteLimits ((localAffine S X).sheafPullback AddCommGrpCat.{u}
      (Scheme.AffineEtale.topology S) X.left.smallEtaleTopology) :=
    (Functor.AbelianLowerShriek.exact_of_preservesFiniteConnectedLimits
      (localAffine S X)).1
  exact preservesFiniteLimits_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso (localAffine S X)
      AddCommGrpCat.{u} (Scheme.AffineEtale.topology S) X.left.smallEtaleTopology)


/-- A concrete left adjoint to small-to-big restriction: restrict to the affine
model and use its small-coefficient Kan extension followed by big sheafification. -/
def smallToBigLeftAdjoint (S : Scheme.{u}) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  letI : ∀ P : S.AffineEtaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (affineInclusion S).op.HasLeftKanExtension P :=
    affineInclusion_op_hasLeftKanExtension S
  (AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
    sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
      (affineInclusion S).op.lan ⋙ functor

/-- Restriction from the big site through the affine model gives the usual
small-site restriction, using the proved affine comparison equivalence. -/
def smallToBigRightIso (S : Scheme.{u}) :
    (affineInclusion S).sheafPushforwardContinuous AddCommGrpCat.{u}
        (AffineEtale.topology S) (S.overGrothendieckTopology @Etale) ⋙
      (AffineEtale.sheafEquiv S AddCommGrpCat.{u}).functor ≅
    (SmallToBig.relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous
      AddCommGrpCat.{u} S.smallEtaleTopology (S.overGrothendieckTopology @Etale) :=
  Functor.isoWhiskerRight
      (Functor.sheafPushforwardContinuousComp (AffineEtale.Spec S)
        (SmallToBig.relocalizationFunctor (𝟙 S)) AddCommGrpCat.{u}
        (AffineEtale.topology S) S.smallEtaleTopology
        (S.overGrothendieckTopology @Etale)).symm
      (AffineEtale.sheafEquiv S AddCommGrpCat.{u}).functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (AffineEtale.sheafEquiv S AddCommGrpCat.{u}).counitIso ≪≫
    Functor.rightUnitor _

/-- An adjunction with a specified left adjoint; no existence hole is used to
select the inverse-image functor. -/
def smallToBigAdjunction (S : Scheme.{u}) :
    smallToBigLeftAdjoint S ⊣
      (SmallToBig.relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous
        AddCommGrpCat.{u} S.smallEtaleTopology (S.overGrothendieckTopology @Etale) :=
  (((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).symm.toAdjunction).comp
    ((((affineInclusion S).op.lanAdjunction AddCommGrpCat.{u}).comp adjunction).restrictFullyFaithful
        (fullyFaithfulSheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u})
        (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _))).ofNatIsoRight
        (smallToBigRightIso S)

/-- Local affine comparison needed for left exactness.  Restrict the affine Kan
extension to the small site of `X` and sheafify there.  This is the local
inverse-image construction, and hence preserves finite limits.  In particular,
this statement does not assert left exactness of the unsheafified Kan extension. -/
theorem affine_local_preservesFiniteLimits (S : Scheme.{u}) (X : Over S) :
    PreservesFiniteLimits
      ((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
        sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        (affineInclusion S).op.lan ⋙
        (Functor.whiskeringLeft X.left.Etaleᵒᵖ (Over S)ᵒᵖ AddCommGrpCat.{u}).obj
          (inclusion X).op ⋙
        presheafToSheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) := by
  let e := Functor.isoWhiskerLeft
    ((Scheme.AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
      sheafToPresheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u})
    (Functor.isoWhiskerRight (asIso ((localAffineSquare S X).lanBaseChange (D := AddCommGrpCat.{u})))
      (presheafToSheaf X.left.smallEtaleTopology AddCommGrpCat.{u}))
  letI := localAffinePullback_preservesFiniteLimits S X
  have h : PreservesFiniteLimits
      ((Scheme.AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
        Functor.sheafPullbackConstruction.sheafPullback (localAffine S X)
          AddCommGrpCat.{u} (Scheme.AffineEtale.topology S) X.left.smallEtaleTopology) := by
    infer_instance
  letI : PreservesFiniteLimits
      (((Scheme.AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
          sheafToPresheaf (Scheme.AffineEtale.topology S) AddCommGrpCat.{u}) ⋙
        ((Functor.whiskeringLeft S.AffineEtaleᵒᵖ S.AffineEtaleᵒᵖ AddCommGrpCat.{u}).obj
            (𝟭 S.AffineEtaleᵒᵖ) ⋙ (localAffine S X).op.lan) ⋙
        presheafToSheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) := by
    simpa only [Functor.whiskeringLeft_obj_id, Functor.id_comp, Functor.assoc,
      Functor.sheafPullbackConstruction.sheafPullback] using h
  exact preservesFiniteLimits_of_natIso e

/-- Finite limits are checked on the local sheafification at each identity object. -/
instance smallToBigLeftAdjoint_preservesFiniteLimits (S : Scheme.{u}) :
    PreservesFiniteLimits (smallToBigLeftAdjoint S) := by
  letI : PreservesFiniteLimits (smallToBigLeftAdjoint S ⋙
      sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u}) := by
    apply preservesFiniteLimits_of_evaluation
    intro X
    letI := affine_local_preservesFiniteLimits S X.unop
    change PreservesFiniteLimits
      (((AffineEtale.sheafEquiv S AddCommGrpCat.{u}).inverse ⋙
        sheafToPresheaf (AffineEtale.topology S) AddCommGrpCat.{u} ⋙
        (affineInclusion S).op.lan ⋙
        (Functor.whiskeringLeft X.unop.left.Etaleᵒᵖ (Over S)ᵒᵖ AddCommGrpCat.{u}).obj
          (inclusion X.unop).op ⋙
        presheafToSheaf X.unop.left.smallEtaleTopology AddCommGrpCat.{u}) ⋙
        sheafToPresheaf X.unop.left.smallEtaleTopology AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation X.unop.left.Etaleᵒᵖ AddCommGrpCat.{u}).obj
          (op (identity X.unop.left)))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (smallToBigLeftAdjoint S)
    (sheafToPresheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})

/-- All existing colimits are preserved by the specified adjunction. -/
instance smallToBigLeftAdjoint_preservesColimits (S : Scheme.{u}) :
    PreservesColimits (smallToBigLeftAdjoint S) :=
  (smallToBigAdjunction S).leftAdjoint_preservesColimits

/-- The finite-colimit interface follows from the specified adjunction. -/
instance smallToBigLeftAdjoint_preservesFiniteColimits (S : Scheme.{u}) :
    PreservesFiniteColimits (smallToBigLeftAdjoint S) := by infer_instance

/-- Additivity of the specified inverse image follows from its preservation of products. -/
instance smallToBigLeftAdjoint_additive (S : Scheme.{u}) :
    (smallToBigLeftAdjoint S).Additive := by
  letI := (smallToBigAdjunction S).isLeftAdjoint
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (smallToBigLeftAdjoint S)
  exact (smallToBigLeftAdjoint S).additive_of_preservesBinaryBiproducts

/-- An existence certificate for the continuous restriction functor at coefficients `u`.
Use `smallToBigLeftAdjoint` and `smallToBigAdjunction` directly for data; this certificate
is deliberately not registered as an instance. -/
theorem smallToBig_isRightAdjoint (S : Scheme.{u}) :
    ((SmallToBig.relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous
      AddCommGrpCat.{u} S.smallEtaleTopology
        (S.overGrothendieckTopology @Etale)).IsRightAdjoint :=
  (smallToBigAdjunction S).isRightAdjoint

/-! ### Same-universe adjunction facade

The generic site construction in `Etale.Small` deliberately keeps its Kan
extension certificates under `UnivLE`.  For additive-group sheaves in the
scheme's own universe, the affine construction above supplies the concrete
left adjoint.  The following names expose that construction and its unit and
lift without selecting any further object by choice.
-/

/-- The restriction functor used by the same-universe small-to-big adjunction. -/
abbrev smallToBigRestriction (S : Scheme.{u}) :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  (SmallToBig.relocalizationFunctor (𝟙 S)).sheafPushforwardContinuous
    AddCommGrpCat.{u} S.smallEtaleTopology (S.overGrothendieckTopology @Etale)

/-- The object part of the canonical same-universe left adjoint. -/
abbrev smallToBigObject (S : Scheme.{u})
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u} :=
  (smallToBigLeftAdjoint S).obj F

/-- The unit of the canonical same-universe small-to-big adjunction. -/
abbrev smallToBigUnit (S : Scheme.{u}) :
    𝟭 (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) ⟶
      smallToBigLeftAdjoint S ⋙ smallToBigRestriction S :=
  (smallToBigAdjunction S).unit

/-- The universal lift along the same-universe restriction functor. -/
def smallToBigLift (S : Scheme.{u})
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : F ⟶ (smallToBigRestriction S).obj G) :
    smallToBigObject S F ⟶ G :=
  ((smallToBigAdjunction S).homEquiv F G).symm α

/-- The unit followed by restriction of the explicit lift is the given map. -/
theorem smallToBigUnit_lift (S : Scheme.{u})
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : F ⟶ (smallToBigRestriction S).obj G) :
    (smallToBigUnit S).app F ≫
        (smallToBigRestriction S).map (smallToBigLift S F G α) = α := by
  change (smallToBigAdjunction S).unit.app F ≫
      (smallToBigRestriction S).map
        (((smallToBigAdjunction S).homEquiv F G).symm α) = α
  simpa only [smallToBigRestriction] using
    ((smallToBigAdjunction S).homEquiv_unit F G
      (((smallToBigAdjunction S).homEquiv F G).symm α)).symm.trans
      (Equiv.apply_symm_apply _ α)

/-- The explicit lift is inverse to the unit formula. -/
theorem smallToBigLift_unit (S : Scheme.{u})
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (β : smallToBigObject S F ⟶ G) :
    smallToBigLift S F G
      ((smallToBigUnit S).app F ≫ (smallToBigRestriction S).map β) = β := by
  change ((smallToBigAdjunction S).homEquiv F G).symm
      ((smallToBigAdjunction S).unit.app F ≫
        (smallToBigRestriction S).map β) = β
  have h := (smallToBigAdjunction S).homEquiv_unit F G β
  rw [← h]
  exact Equiv.symm_apply_apply _ β

/-- The object, unit component, and lift component of the local reflector are
the explicit formulas supplied by `obj`, `unitApp`, and `liftApp`. -/
theorem functor_obj_formula (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (functor (S := S)).obj P = sheaf P := rfl

theorem functor_unit_formula (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    (unit P).app (op X) = unitApp P X := rfl

theorem functor_lift_formula {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (S.overGrothendieckTopology @Etale) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) (X : Over S) :
    (lift F α).hom.app (op X) = liftApp F α X := rfl

end AlgebraicGeometry.Scheme.Etale.SmallSheafify
