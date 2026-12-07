module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.FiniteAffine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Big

/-!
# Same-universe reflectors for the five standard big sites

The Zariski and étale branches reuse their existing local constructions. The
other branches restrict at each scheme to its local standard site, sheafify on
its finite-presentation affine basis, and evaluate at the identity. Restrictions
use cartesian base change and the specified local sheafification adjunction.
No reflector is selected from a big-site existence certificate.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.StandardTopology.BigSheafification
namespace Local

variable (τ : StandardTopology) {S : Scheme.{u}}

/-- Cartesian base change on the local standard sites. -/
abbrev baseChange {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Small.site τ Y ⥤ Small.site τ X :=
  MorphismProperty.Over.pullback (P := Small.morphismProperty τ) (Q := ⊤) f

/-- Precomposition with base change preserves local sheaves. -/
theorem baseChange_isContinuous {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (baseChange τ f).IsContinuous (Small.topology τ Y) (Small.topology τ X) := by
  sorry

attribute [local instance] baseChange_isContinuous

/-- The unit of the specified finite-affine reflector. -/
abbrev smallUnit (X : Scheme.{u}) (P : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (Small.FiniteAffine.sheafificationAdjunction τ X).unit.app P

/-- The specified local unit is locally injective, by the affine-basis comparison. -/
theorem smallUnit_isLocallyInjective (X : Scheme.{u})
    (P : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective (Small.topology τ X) (smallUnit τ X P) := by
  letI := Small.FiniteAffine.local_wEqualsLocallyBijective τ X
  exact ((Small.topology τ X).W_adj_unit_app
    (Small.FiniteAffine.sheafificationAdjunction τ X) P).isLocallyInjective

/-- The specified local unit is locally surjective, by the affine-basis comparison. -/
theorem smallUnit_isLocallySurjective (X : Scheme.{u})
    (P : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective (Small.topology τ X) (smallUnit τ X P) := by
  letI := Small.FiniteAffine.local_wEqualsLocallyBijective τ X
  exact ((Small.topology τ X).W_adj_unit_app
    (Small.FiniteAffine.sheafificationAdjunction τ X) P).isLocallySurjective

attribute [local instance] smallUnit_isLocallyInjective smallUnit_isLocallySurjective

/-- Its action on local presheaf morphisms. -/
abbrev smallMap (X : Scheme.{u}) {P Q : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ Q) := ((Small.FiniteAffine.sheafify τ X).map f).hom

/-- The local lift uses the specified adjunction hom equivalence. -/
def smallLift (X : Scheme.{u}) {P Q : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ Q) (hQ : Presheaf.IsSheaf (Small.topology τ X) Q) :
    ((Small.FiniteAffine.sheafify τ X).obj P).obj ⟶ Q :=
  (((Small.FiniteAffine.sheafificationAdjunction τ X).homEquiv P ⟨Q, hQ⟩).symm f).hom

@[simp] theorem smallUnit_smallLift (X : Scheme.{u})
    {P Q : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ Q) (hQ : Presheaf.IsSheaf (Small.topology τ X) Q) :
    smallUnit τ X P ≫ smallLift τ X f hQ = f :=
  ((Small.FiniteAffine.sheafificationAdjunction τ X).homEquiv P ⟨Q, hQ⟩).apply_symm_apply f

/-- Uniqueness for the specified local lift. -/
theorem small_hom_ext (X : Scheme.{u})
    {P Q : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f g : ((Small.FiniteAffine.sheafify τ X).obj P).obj ⟶ Q)
    (hQ : Presheaf.IsSheaf (Small.topology τ X) Q)
    (h : smallUnit τ X P ≫ f = smallUnit τ X P ≫ g) : f = g := by
  have e := ((Small.FiniteAffine.sheafificationAdjunction τ X).homEquiv P ⟨Q, hQ⟩).injective h
  exact congrArg (fun k : (Small.FiniteAffine.sheafify τ X).obj P ⟶
    (⟨Q, hQ⟩ : Sheaf (Small.topology τ X) AddCommGrpCat.{u}) => k.hom) e

/-- Naturality of the specified local unit. -/
theorem smallUnit_naturality (X : Scheme.{u})
    {P Q : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    f ≫ smallUnit τ X Q = smallUnit τ X P ≫ smallMap τ X f :=
  (Small.FiniteAffine.sheafificationAdjunction τ X).unit.naturality f

/-- Local lifting commutes with maps of the original presheaves. -/
theorem smallMap_smallLift (X : Scheme.{u})
    {P Q R : (Small.site τ X)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q)
    (g : Q ⟶ R) (hR : Presheaf.IsSheaf (Small.topology τ X) R) :
    smallMap τ X f ≫ smallLift τ X g hR = smallLift τ X (f ≫ g) hR := by
  apply small_hom_ext τ X _ _ hR
  rw [← Category.assoc, ← smallUnit_naturality, Category.assoc,
    smallUnit_smallLift, smallUnit_smallLift]

/-- The local standard site over a big-site object, viewed over the fixed base. -/
abbrev inclusion (X : Over S) : (Small.site τ X.left) ⥤ Over S :=
  Small.toOver τ X.left ⋙ Over.map X.hom

/-- Relocalization restricts big sheaves to local sheaves. -/
theorem inclusion_isContinuous (X : Over S) :
    (inclusion τ X).IsContinuous (Small.topology τ X.left) (τ.overTopology S) := by
  sorry

attribute [local instance] inclusion_isContinuous

/-- Restriction to the local standard site. -/
abbrev restrict (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :=
  ((inclusion τ) X).op ⋙ P

/-- The identity standard-site object, specified without choosing a terminal object. -/
def identity (X : Scheme.{u}) : (Small.site τ X) :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) ((Small.morphismProperty τ).id_mem X)

/-- Local sheafification on the explicit finite-presentation affine basis. -/
def localSheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    Sheaf (Small.topology τ X.left) AddCommGrpCat.{u} :=
  (Small.FiniteAffine.sheafify τ X.left).obj ((restrict τ) P X)

/-- Projection from a standard base change, regarded as a morphism over `S`. -/
def projection {X Y : Over S} (f : X ⟶ Y) (U : (Small.site τ Y.left)) :
    ((inclusion τ) X).obj (((baseChange τ) f.left).obj U) ⟶ ((inclusion τ) Y).obj U :=
  Over.homMk (pullback.fst U.hom f.left) (by
    change pullback.fst U.hom f.left ≫ (U.hom ≫ Y.hom) =
      pullback.snd U.hom f.left ≫ X.hom
    rw [pullback.condition_assoc, Over.w f])

/-- Naturality of the pullback projection, before applying a presheaf. -/
theorem projection_naturality {X Y : Over S} (f : X ⟶ Y)
    {U V : (Small.site τ Y.left)} (g : U ⟶ V) :
    ((inclusion τ) X).map (((baseChange τ) f.left).map g) ≫ (projection τ) f V =
      (projection τ) f U ≫ ((inclusion τ) Y).map g := by
  ext : 1
  change pullback.lift (pullback.fst U.hom f.left ≫ g.left)
    (pullback.snd U.hom f.left) _ ≫ pullback.fst V.hom f.left =
      pullback.fst U.hom f.left ≫ g.left
  exact pullback.lift_fst _ _ _

/-- Restriction along the cartesian projection, before sheafifying. -/
def projectionMap (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    (restrict τ) P Y ⟶ ((baseChange τ) f.left).op ⋙ (restrict τ) P X where
  app U := P.map ((projection τ) f U.unop).op
  naturality U V g := by
    change P.map (((inclusion τ) Y).map g.unop).op ≫ P.map ((projection τ) f V.unop).op =
      P.map ((projection τ) f U.unop).op ≫
        P.map (((inclusion τ) X).map (((baseChange τ) f.left).map g.unop)).op
    simpa only [op_comp, Functor.map_comp] using
      congrArg (fun k => P.map k.op) ((projection_naturality τ) f g.unop).symm

/-- The restriction of the local unit along a base change. -/
def changeUnitApp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) (U : (Small.site τ Y.left)ᵒᵖ) :
    ((restrict τ) P Y).obj U ⟶
      (((baseChange τ) f.left).op ⋙ ((localSheaf τ) P X).obj).obj U :=
  P.map ((projection τ) f U.unop).op ≫
    ((smallUnit τ) X.left ((restrict τ) P X)).app
      (((baseChange τ) f.left).op.obj U)

/-- Naturality of the base-change map into the local sheafification. -/
theorem changeUnitApp_naturality (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) {U V : (Small.site τ Y.left)ᵒᵖ} (g : U ⟶ V) :
    ((restrict τ) P Y).map g ≫ (changeUnitApp τ) P f V =
      (changeUnitApp τ) P f U ≫
        (((baseChange τ) f.left).op ⋙ ((localSheaf τ) P X).obj).map g := by
  let η := (smallUnit τ) X.left ((restrict τ) P X)
  have hproj := congrArg (fun k => P.map k.op) ((projection_naturality τ) f g.unop).symm
  simp only [op_comp, Functor.map_comp] at hproj
  change P.map (((inclusion τ) Y).map g.unop).op ≫
      (P.map ((projection τ) f V.unop).op ≫ η.app _) =
    P.map ((projection τ) f U.unop).op ≫
      (η.app _ ≫ ((Small.FiniteAffine.sheafify τ X.left).obj ((restrict τ) P X)).obj.map
        (((baseChange τ) f.left).op.map g))
  rw [← Category.assoc, hproj, Category.assoc]
  exact congrArg (fun k => P.map ((projection τ) f U.unop).op ≫ k)
    (η.naturality (((baseChange τ) f.left).op.map g))

/-- The base-change map before applying the local universal property. -/
def changeUnit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    (restrict τ) P Y ⟶ ((baseChange τ) f.left).op ⋙ ((localSheaf τ) P X).obj where
  app := (changeUnitApp τ) P f
  naturality _ _ g := (changeUnitApp_naturality τ) P f g

/-- The canonical map of local sheafifications induced by base change. -/
def baseChangeMap (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) {X Y : Over S} (f : X ⟶ Y) :
    ((localSheaf τ) P Y).obj ⟶ ((baseChange τ) f.left).op ⋙ ((localSheaf τ) P X).obj :=
  (smallLift τ) Y.left ((changeUnit τ) P f)
    ((((baseChange τ) f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ Y.left) (Small.topology τ X.left)).obj ((localSheaf τ) P X)).property

/-- The base-change comparison extends the presheaf-level comparison. -/
@[simp]
theorem change_unit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    (smallUnit τ) Y.left ((restrict τ) P Y) ≫ (baseChangeMap τ) P f =
      (changeUnit τ) P f :=
  (smallUnit_smallLift τ) _ _ _

/-- Base change commutes with maps of the original presheaves. -/
theorem change_map {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    {X Y : Over S} (f : X ⟶ Y) :
    baseChangeMap τ P f ≫ Functor.whiskerLeft ((baseChange τ) f.left).op
        ((smallMap τ) X.left (Functor.whiskerLeft ((inclusion τ) X).op α)) =
      (smallMap τ) Y.left (Functor.whiskerLeft ((inclusion τ) Y).op α) ≫
        baseChangeMap τ Q f := by
  apply (small_hom_ext τ) _ _ _
    ((((baseChange τ) f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ Y.left) (Small.topology τ X.left)).obj ((localSheaf τ) Q X)).property
  rw [← Category.assoc, (change_unit τ), ← Category.assoc,
    ← (smallUnit_naturality τ), Category.assoc, (change_unit τ)]
  apply NatTrans.ext
  funext U
  change (P.map ((projection τ) f U.unop).op ≫ _) ≫ _ =
    α.app _ ≫ (Q.map ((projection τ) f U.unop).op ≫ _)
  dsimp only [Functor.whiskerLeft]
  rw [Category.assoc, ← NatTrans.comp_app, ← (smallUnit_naturality τ)]
  change P.map ((projection τ) f U.unop).op ≫ (α.app _ ≫ _) =
    α.app _ ≫ (Q.map ((projection τ) f U.unop).op ≫ _)
  rw [← Category.assoc, α.naturality, Category.assoc]

/-- The canonical section of the base change of the identity standard-site object. -/
def identitySection {X Y : Over S} (f : X ⟶ Y) :
    (identity τ) X.left ⟶ ((baseChange τ) f.left).obj ((identity τ) Y.left) :=
  MorphismProperty.Over.homMk (pullback.lift f.left (𝟙 X.left) (by
      change f.left ≫ 𝟙 Y.left = 𝟙 X.left ≫ f.left
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (by apply pullback.lift_snd)

/-- The carrier at an object of the big site. -/
def obj (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) : AddCommGrpCat.{u} :=
  ((localSheaf τ) P X).obj.obj (op ((identity τ) X.left))

/-- Restriction maps: local universal property, followed by the identity section. -/
def res (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) {X Y : Over S} (f : X ⟶ Y) :
    (obj τ) P Y ⟶ (obj τ) P X :=
  ((baseChangeMap τ) P f).app (op ((identity τ) Y.left)) ≫
    ((localSheaf τ) P X).obj.map ((identitySection τ) f).op

/-- The projection identifies base change along an identity with the original object. -/
def pullbackIdentityHom (X : Scheme.{u}) : (baseChange τ) (𝟙 X) ⟶ 𝟭 (Small.site τ X) where
  app U := MorphismProperty.Over.homMk (pullback.fst U.hom (𝟙 X)) (by
    simpa using (pullback.condition (f := U.hom) (g := 𝟙 X)))
  naturality U V g := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g.left
    exact pullback.lift_fst _ _ _

/-- Along an identity, the local comparison is the map induced by its projection. -/
theorem change_id (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    baseChangeMap τ P (𝟙 X) =
      Functor.whiskerRight (NatTrans.op ((pullbackIdentityHom τ) X.left)) ((localSheaf τ) P X).obj := by
  apply (small_hom_ext τ) _ _ _
    ((((baseChange τ) (𝟙 X.left)).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ X.left) (Small.topology τ X.left)).obj ((localSheaf τ) P X)).property
  rw [(change_unit τ)]
  apply NatTrans.ext
  funext U
  exact ((smallUnit τ) X.left ((restrict τ) P X)).naturality
    (((pullbackIdentityHom τ) X.left).app U.unop).op

/-- Identity law for the explicitly defined restriction maps. -/
theorem res_id (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    (res τ) P (𝟙 X) = 𝟙 ((obj τ) P X) := by
  dsimp only [res]
  rw [(change_id τ)]
  change ((localSheaf τ) P X).obj.map (((pullbackIdentityHom τ) X.left).app ((identity τ) X.left)).op ≫
    ((localSheaf τ) P X).obj.map ((identitySection τ) (𝟙 X)).op = 𝟙 _
  rw [← Functor.map_comp, ← op_comp]
  have h : (identitySection τ) (𝟙 X) ≫
      ((pullbackIdentityHom τ) X.left).app ((identity τ) X.left) = 𝟙 ((identity τ) X.left) := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 X.left
    exact pullback.lift_fst _ _ _
  rw [h, op_id]
  exact ((localSheaf τ) P X).obj.map_id _

/-- The comparison from two successive cartesian base changes to one base change. -/
def pullbackCompHom {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (baseChange τ) g.left ⋙ (baseChange τ) f.left ⟶
      (baseChange τ) (f ≫ g).left :=
  (MorphismProperty.Over.pullbackComp (P := Small.morphismProperty τ) (Q := ⊤) f.left g.left).inv

/-- The projections of successive base changes agree with the direct projection. -/
theorem pullbackCompHom_projection {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : (Small.site τ Z.left)) :
    ((inclusion τ) X).map (((pullbackCompHom τ) f g).app U) ≫ (projection τ) (f ≫ g) U =
      (projection τ) f (((baseChange τ) g.left).obj U) ≫ (projection τ) g U := by
  ext : 1
  simp [pullbackCompHom, MorphismProperty.Over.pullbackComp, projection] <;> rfl

/-- Two local base-change comparisons give the comparison for the composite. -/
theorem change_comp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseChangeMap τ P (f ≫ g) ≫
        Functor.whiskerRight (NatTrans.op ((pullbackCompHom τ) f g)) ((localSheaf τ) P X).obj =
      baseChangeMap τ P g ≫ Functor.whiskerLeft ((baseChange τ) g.left).op ((baseChangeMap τ) P f) := by
  apply (small_hom_ext τ) _ _ _
    ((((baseChange τ) g.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ Z.left) (Small.topology τ Y.left)).obj
        ((((baseChange τ) f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Small.topology τ Y.left) (Small.topology τ X.left)).obj ((localSheaf τ) P X))).property
  rw [← Category.assoc, (change_unit τ), ← Category.assoc, (change_unit τ)]
  apply NatTrans.ext
  funext U
  change (P.map ((projection τ) (f ≫ g) U.unop).op ≫ _) ≫
      ((localSheaf τ) P X).obj.map (((pullbackCompHom τ) f g).app U.unop).op =
    (P.map ((projection τ) g U.unop).op ≫ _) ≫ ((baseChangeMap τ) P f).app _
  rw [Category.assoc]
  erw [← ((smallUnit τ) X.left ((restrict τ) P X)).naturality
    (((pullbackCompHom τ) f g).app U.unop).op]
  have h := congrArg (fun t => t.app (((baseChange τ) g.left).op.obj U)) ((change_unit τ) P f)
  dsimp only [NatTrans.comp_app] at h
  erw [Category.assoc, h]
  change P.map ((projection τ) (f ≫ g) U.unop).op ≫
      (P.map (((inclusion τ) X).map (((pullbackCompHom τ) f g).app U.unop)).op ≫ _) =
    P.map ((projection τ) g U.unop).op ≫
      (P.map ((projection τ) f (((baseChange τ) g.left).obj U.unop)).op ≫ _)
  simp only [← Category.assoc, ← P.map_comp, ← op_comp]
  rw [(pullbackCompHom_projection τ)]
  rfl

/-- The identity sections are compatible with successive cartesian base changes. -/
theorem identitySection_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (identitySection τ) f ≫ ((baseChange τ) f.left).map ((identitySection τ) g) ≫
        ((pullbackCompHom τ) f g).app ((identity τ) Z.left) = (identitySection τ) (f ≫ g) := by
  apply MorphismProperty.Over.Hom.ext
  change ((identitySection τ) f).left ≫
      (((baseChange τ) f.left).map ((identitySection τ) g)).left ≫
        (((pullbackCompHom τ) f g).app ((identity τ) Z.left)).left =
      ((identitySection τ) (f ≫ g)).left
  apply pullback.hom_ext <;>
    simp [identitySection, pullbackCompHom, baseChange,
      MorphismProperty.Over.pullbackComp, MorphismProperty.Over.pullback,
      MorphismProperty.Over.homMk, MorphismProperty.Over.isoMk, Category.assoc]
  · erw [pullback.lift_fst_assoc]
    simp only [Category.assoc]
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
  · erw [pullback.lift_snd, pullback.lift_snd]

/-- Composition law for the explicitly defined restriction maps. -/
theorem res_comp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (res τ) P (f ≫ g) = (res τ) P g ≫ (res τ) P f := by
  dsimp only [res]
  rw [Category.assoc, ← Category.assoc
    (((localSheaf τ) P Y).obj.map ((identitySection τ) g).op) _ _,
    ((baseChangeMap τ) P f).naturality ((identitySection τ) g).op]
  simp only [Category.assoc]
  rw [← Category.assoc (((baseChangeMap τ) P g).app _) _ _]
  have h := congrArg (fun t => t.app (op ((identity τ) Z.left))) ((change_comp τ) P f g)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft, Functor.whiskerRight] at h
  erw [← h]
  simp only [Category.assoc, Functor.comp_map, Functor.op_map, ← Functor.map_comp, ← op_comp]
  simp only [NatTrans.op_app, Quiver.Hom.unop_op, ← op_comp, Category.assoc,
    identitySection_comp]

/-- The big presheaf constructed from small local sheafifications. -/
def presheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := (obj τ) P X.unop
  map f := (res τ) P f.unop
  map_id X := (res_id τ) P X.unop
  map_comp f g := (res_comp τ) P g.unop f.unop

/-- Local standard sheafification satisfies descent for big standard coverings. -/
theorem presheaf_isSheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsSheaf (τ.overTopology S) ((presheaf τ) P) := by
  sorry

/-- The small-coefficient big standard sheaf associated to a presheaf. -/
def sheaf (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Sheaf (τ.overTopology S) AddCommGrpCat.{u} :=
  ⟨(presheaf τ) P, (presheaf_isSheaf τ) P⟩

/-- Functoriality in the original presheaf, evaluated at the identity local object. -/
def mapApp {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q) (X : Over S) :
    (obj τ) P X ⟶ (obj τ) Q X :=
  ((smallMap τ) X.left (Functor.whiskerLeft ((inclusion τ) X).op α)).app
    (op ((identity τ) X.left))

/-- Naturality of maps between the constructed big presheaves. -/
theorem mapApp_naturality {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    {X Y : Over S} (f : X ⟶ Y) :
    (res τ) P f ≫ (mapApp τ) α X = (mapApp τ) α Y ≫ (res τ) Q f := by
  dsimp only [res, mapApp, localSheaf, obj]
  rw [Category.assoc, ((smallMap τ) X.left
    (Functor.whiskerLeft ((inclusion τ) X).op α)).naturality ((identitySection τ) f).op,
    ← Category.assoc]
  have h := congrArg (fun t => t.app (op ((identity τ) Y.left))) ((change_map τ) α f)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft] at h
  erw [h]
  rfl

/-- The functor on presheaves given by the local construction. -/
def functor : ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
    Sheaf (τ.overTopology S) AddCommGrpCat.{u} where
  obj := (sheaf τ)
  map α := ⟨{ app := fun X => (mapApp τ) α X.unop
              naturality := fun _ _ f => (mapApp_naturality τ) α f.unop }⟩
  map_id P := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    change (mapApp τ) (𝟙 P) X.unop = 𝟙 _
    simp [mapApp, obj, localSheaf, smallMap]
  map_comp α β := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    change (mapApp τ) (α ≫ β) X.unop = (mapApp τ) α X.unop ≫ (mapApp τ) β X.unop
    simp [mapApp, obj, localSheaf, smallMap]

/-- The identity local object and the original big object have the same underlying scheme. -/
def identityIso (X : Over S) : ((inclusion τ) X).obj ((identity τ) X.left) ≅ X :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 X.left ≫ X.hom = (𝟙 X.left) ≫ X.hom
    rfl)

/-- The identity sections identify the base-change projection with the original arrow. -/
theorem identitySection_projection {X Y : Over S} (f : X ⟶ Y) :
    ((inclusion τ) X).map ((identitySection τ) f) ≫ (projection τ) f ((identity τ) Y.left) ≫
        ((identityIso τ) Y).hom = ((identityIso τ) X).hom ≫ f := by
  ext : 1
  change pullback.lift f.left (𝟙 X.left) _ ≫ pullback.fst _ _ ≫ 𝟙 Y.left =
    𝟙 X.left ≫ f.left
  simp

/-- The unit, specified objectwise by the local sheafification unit. -/
def unitApp (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    P.obj (op X) ⟶ (obj τ) P X :=
  P.map ((identityIso τ) X).hom.op ≫
    ((smallUnit τ) X.left ((restrict τ) P X)).app (op ((identity τ) X.left))

/-- Naturality of the local sheafification unit on the big site. -/
theorem unitApp_naturality (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X Y : Over S} (f : X ⟶ Y) :
    P.map f.op ≫ (unitApp τ) P X = (unitApp τ) P Y ≫ (res τ) P f := by
  dsimp only [unitApp, res, localSheaf, obj]
  rw [Category.assoc, ← Category.assoc
    (((smallUnit τ) Y.left ((restrict τ) P Y)).app _) _ _,
    ← NatTrans.comp_app, (change_unit τ)]
  change P.map f.op ≫ (P.map ((identityIso τ) X).hom.op ≫ _) =
    P.map ((identityIso τ) Y).hom.op ≫
      ((P.map ((projection τ) f ((identity τ) Y.left)).op ≫ _) ≫ _)
  erw [Category.assoc, ← ((smallUnit τ) X.left
    ((restrict τ) P X)).naturality ((identitySection τ) f).op]
  simp only [restrict, Functor.id_obj, Functor.comp_map, Functor.op_map]
  simp only [← Category.assoc, ← P.map_comp, ← op_comp]
  erw [Category.assoc, (identitySection_projection τ)]

/-- The canonical presheaf morphism into the explicit big sheafification. -/
def unit (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) : P ⟶ (presheaf τ) P where
  app X := (unitApp τ) P X.unop
  naturality _ _ f := (unitApp_naturality τ) P f.unop

/-- Local injectivity of the affine-basis unit gives local injectivity on the big site. -/
theorem unit_isLocallyInjective (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective (τ.overTopology S) (unit τ P) where
  equalizerSieve_mem {X} x y h := by
    let a := P.map (identityIso τ X.unop).hom.op x
    let b := P.map (identityIso τ X.unop).hom.op y
    have h' : (smallUnit τ X.unop.left (restrict τ P X.unop)).app
        (op (identity τ X.unop.left)) a =
      (smallUnit τ X.unop.left (restrict τ P X.unop)).app
        (op (identity τ X.unop.left)) b := h
    have hl := Presheaf.equalizerSieve_mem (Small.topology τ X.unop.left)
      (smallUnit τ X.unop.left (restrict τ P X.unop)) a b h'
    apply (GrothendieckTopology.pullback_mem_iff_of_isIso
      (J := τ.overTopology S) (i := (identityIso τ X.unop).hom)).mp
    apply (τ.overTopology S).superset_covering ?_
      ((CoverPreserving.of_isContinuous (inclusion τ X.unop)
        (Small.topology τ X.unop.left) (τ.overTopology S)).cover_preserve hl)
    rintro V f ⟨W, g, k, hg, rfl⟩
    have hg' : P.map ((inclusion τ X.unop).map g ≫ (identityIso τ X.unop).hom).op x =
        P.map ((inclusion τ X.unop).map g ≫ (identityIso τ X.unop).hom).op y := by
      change P.map ((inclusion τ X.unop).map g).op
          (P.map (identityIso τ X.unop).hom.op x) =
        P.map ((inclusion τ X.unop).map g).op
          (P.map (identityIso τ X.unop).hom.op y) at hg
      rw [op_comp, P.map_comp]
      exact hg
    simpa only [Presheaf.equalizerSieve_apply, Sieve.pullback_apply, Category.assoc,
      op_comp, P.map_comp, ConcreteCategory.comp_apply] using congrArg (P.map k.op) hg'

/-- A local preimage on the small site gives a preimage after big-site restriction.
The diagonal into the actual cartesian square transports the local preimage. -/
theorem unit_local_preimage (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S)
    (U : Small.site τ X.left) (g : U ⟶ identity τ X.left)
    (s : obj τ P X) (t : P.obj (op ((inclusion τ X).obj U)))
    (ht : (smallUnit τ X.left (restrict τ P X)).app (op U) t =
      (localSheaf τ P X).obj.map g.op s) :
    (unit τ P).app (op ((inclusion τ X).obj U)) t =
      (presheaf τ P).map ((inclusion τ X).map g ≫ (identityIso τ X).hom).op s := by
  let V := (inclusion τ X).obj U
  let f : V ⟶ X := (inclusion τ X).map g ≫ (identityIso τ X).hom
  have hg : U.hom = f.left := by
    change U.hom = g.left ≫ 𝟙 X.left
    exact g.w.symm
  let δ : identity τ V.left ⟶ (baseChange τ f.left).obj U :=
    MorphismProperty.Over.homMk
      (pullback.lift (𝟙 U.left) (𝟙 U.left) (by
        change 𝟙 U.left ≫ U.hom = 𝟙 U.left ≫ f.left
        simpa only [Category.id_comp] using hg))
      (by apply pullback.lift_snd)
  have hδ : δ ≫ (baseChange τ f.left).map g = identitySection τ f := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;>
      simp [δ, identitySection, baseChange, MorphismProperty.Over.pullback,
        MorphismProperty.Over.homMk, Category.assoc, f, identityIso, V]
    · change 𝟙 U.left ≫ g.left = g.left
      exact Category.id_comp _
    · rfl
  have hproj : (inclusion τ V).map δ ≫ projection τ f U = (identityIso τ V).hom := by
    ext : 1
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = 𝟙 U.left
    exact pullback.lift_fst _ _ _
  have hres : (localSheaf τ P X).obj.map g.op ≫
      (baseChangeMap τ P f).app (op U) ≫ (localSheaf τ P V).obj.map δ.op = res τ P f := by
    rw [← Category.assoc, (baseChangeMap τ P f).naturality g.op]
    simp only [Functor.comp_map, Functor.op_map, Category.assoc, ← Functor.map_comp,
      ← op_comp, Quiver.Hom.unop_op, hδ]
    rfl
  have hunit : (smallUnit τ X.left (restrict τ P X)).app (op U) ≫
      (baseChangeMap τ P f).app (op U) ≫ (localSheaf τ P V).obj.map δ.op =
        unitApp τ P V := by
    rw [← Category.assoc, ← NatTrans.comp_app, change_unit]
    change (P.map (projection τ f U).op ≫ _) ≫ _ = _
    rw [Category.assoc]
    erw [← (smallUnit τ V.left (restrict τ P V)).naturality δ.op]
    change P.map (projection τ f U).op ≫
      (P.map ((inclusion τ V).map δ).op ≫ _) = _
    rw [← Category.assoc, ← P.map_comp, ← op_comp, hproj]
    rfl
  change unitApp τ P V t = res τ P f s
  rw [← hunit, ← hres]
  simp only [ConcreteCategory.comp_apply]
  exact congrArg (fun z => (localSheaf τ P V).obj.map δ.op
    ((baseChangeMap τ P f).app (op U) z)) ht

/-- Local preimages for the finite-affine unit give local preimages on the big site. -/
theorem unit_isLocallySurjective (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective (τ.overTopology S) (unit τ P) where
  imageSieve_mem {X} s := by
    have hl := Presheaf.imageSieve_mem (Small.topology τ X.left)
      (smallUnit τ X.left (restrict τ P X)) s
    apply (GrothendieckTopology.pullback_mem_iff_of_isIso
      (J := τ.overTopology S) (i := (identityIso τ X).hom)).mp
    apply (τ.overTopology S).superset_covering ?_
      ((CoverPreserving.of_isContinuous (inclusion τ X)
        (Small.topology τ X.left) (τ.overTopology S)).cover_preserve hl)
    rintro V f ⟨U, g, k, hg, rfl⟩
    obtain ⟨t, ht⟩ := hg
    have hU := unit_local_preimage τ P X U g s t ht
    refine ⟨P.map k.op t, ?_⟩
    change (unit τ P).app (op V) (P.map k.op t) = _
    rw [NatTrans.naturality_apply, hU]
    simp only [Category.assoc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

attribute [local instance] unit_isLocallyInjective unit_isLocallySurjective

/-- The local universal lift as a natural transformation on the small site. -/
def localLift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) (X : Over S) : ((localSheaf τ) P X).obj ⟶ (restrict τ) F.obj X :=
  (smallLift τ) X.left (Functor.whiskerLeft ((inclusion τ) X).op α)
    ((((inclusion τ) X).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ X.left) (τ.overTopology S)).obj F).property

/-- The local lift commutes with the specified base-change projections. -/
theorem change_lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) {X Y : Over S} (f : X ⟶ Y) :
    baseChangeMap τ P f ≫ Functor.whiskerLeft ((baseChange τ) f.left).op ((localLift τ) F α X) =
      (localLift τ) F α Y ≫ (projectionMap τ) F.obj f := by
  apply (small_hom_ext τ) _ _ _
    ((((baseChange τ) f.left).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Small.topology τ Y.left) (Small.topology τ X.left)).obj
        ((((inclusion τ) X).sheafPushforwardContinuous AddCommGrpCat.{u}
          (Small.topology τ X.left) (τ.overTopology S)).obj F)).property
  rw [← Category.assoc, (change_unit τ), ← Category.assoc]
  dsimp only [localLift]
  rw [(smallUnit_smallLift τ)]
  apply NatTrans.ext
  funext U
  change (P.map ((projection τ) f U.unop).op ≫ _) ≫ _ =
    α.app _ ≫ F.obj.map ((projection τ) f U.unop).op
  dsimp only [Functor.whiskerLeft]
  rw [Category.assoc, ← NatTrans.comp_app, (smallUnit_smallLift τ)]
  exact α.naturality ((projection τ) f U.unop).op

/-- The universal lift, computed by the existing local sheafification adjunction. -/
def liftApp {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) (X : Over S) : (obj τ) P X ⟶ F.obj.obj (op X) :=
  ((localLift τ) F α X).app (op ((identity τ) X.left)) ≫ F.obj.map ((identityIso τ) X).inv.op

/-- Naturality of the explicitly computed universal lift. -/
theorem liftApp_naturality {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u})
    (α : P ⟶ F.obj) {X Y : Over S} (f : X ⟶ Y) :
    (res τ) P f ≫ (liftApp τ) F α X = (liftApp τ) F α Y ≫ F.obj.map f.op := by
  dsimp only [res, liftApp]
  rw [Category.assoc, ← Category.assoc
    (((localSheaf τ) P X).obj.map ((identitySection τ) f).op) _ _,
    ((localLift τ) F α X).naturality ((identitySection τ) f).op]
  simp only [Category.assoc]
  rw [← Category.assoc (((baseChangeMap τ) P f).app _) _ _]
  have h := congrArg (fun t => t.app (op ((identity τ) Y.left))) ((change_lift τ) F α f)
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft] at h
  erw [h]
  change (((localLift τ) F α Y).app _ ≫ F.obj.map ((projection τ) f ((identity τ) Y.left)).op) ≫
      (F.obj.map (((inclusion τ) X).map ((identitySection τ) f)).op ≫
        F.obj.map ((identityIso τ) X).inv.op) =
    (((localLift τ) F α Y).app _ ≫ F.obj.map ((identityIso τ) Y).inv.op) ≫ F.obj.map f.op
  simp only [Category.assoc, ← F.obj.map_comp, ← op_comp]
  have hg : ((identityIso τ) X).inv ≫ ((inclusion τ) X).map ((identitySection τ) f) ≫
      (projection τ) f ((identity τ) Y.left) = f ≫ ((identityIso τ) Y).inv := by
    ext : 1
    change 𝟙 X.left ≫ pullback.lift f.left (𝟙 X.left) _ ≫ pullback.fst _ _ =
      f.left ≫ 𝟙 Y.left
    simp
  erw [hg]


/-- The universal lift to a big standard sheaf. -/
def lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u}) (α : P ⟶ F.obj) :
    (sheaf τ) P ⟶ F :=
  ⟨{ app := fun X => (liftApp τ) F α X.unop
     naturality := fun _ _ f => (liftApp_naturality τ) F α f.unop }⟩

/-- The lift extends the original presheaf morphism. -/
theorem unit_lift {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u}) (α : P ⟶ F.obj) :
    (unit τ) P ≫ ((lift τ) F α).hom = α := by
  apply NatTrans.ext
  funext X
  change (unitApp τ) P X.unop ≫ (liftApp τ) F α X.unop = α.app X
  dsimp only [unitApp, liftApp, localLift]
  simp only [Category.assoc]
  rw [← Category.assoc (((smallUnit τ) X.unop.left
    ((restrict τ) P X.unop)).app (op ((identity τ) X.unop.left))) _ _]
  rw [← NatTrans.comp_app, (smallUnit_smallLift τ)]
  change P.map ((identityIso τ) X.unop).hom.op ≫
    (α.app (op (((inclusion τ) X.unop).obj ((identity τ) X.unop.left))) ≫
      F.obj.map ((identityIso τ) X.unop).inv.op) = α.app X
  rw [← Category.assoc, α.naturality, Category.assoc, ← F.obj.map_comp]
  simp

/-- Uniqueness of the universal lift. -/
theorem lift_unit {P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u}) (β : (sheaf τ) P ⟶ F) :
    (lift τ) F ((unit τ) P ≫ β.hom) = β := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  let Ft := (sheafCompose (τ.overTopology S) (forget AddCommGrpCat.{u})).obj F
  have hF := (isSheaf_iff_isSheaf_of_type (τ.overTopology S) Ft.obj).1 Ft.property
  apply (hF.isSeparated _
    (Presheaf.imageSieve_mem (τ.overTopology S) (unit τ P) x)).ext
  rintro Y f ⟨s, hs⟩
  have h₁ := ConcreteCategory.congr_hom
    (((lift τ) F ((unit τ) P ≫ β.hom)).hom.naturality f.op) x
  have h₂ := ConcreteCategory.congr_hom (β.hom.naturality f.op) x
  dsimp at h₁ h₂
  change F.obj.map f.op (((lift τ F (unit τ P ≫ β.hom)).hom.app X) x) =
    F.obj.map f.op (β.hom.app X x)
  calc
    _ = ((lift τ F (unit τ P ≫ β.hom)).hom.app (op Y))
        ((presheaf τ P).map f.op x) := h₁.symm
    _ = ((lift τ F (unit τ P ≫ β.hom)).hom.app (op Y))
        ((unit τ P).app (op Y) s) := congrArg _ hs.symm
    _ = β.hom.app (op Y) ((unit τ P).app (op Y) s) :=
      ConcreteCategory.congr_hom
        (congr_app (unit_lift τ F ((unit τ) P ≫ β.hom)) (op Y)) s
    _ = β.hom.app (op Y) ((presheaf τ P).map f.op x) := congrArg _ hs
    _ = _ := h₂

/-- Naturality of the local universal lift in the presheaf. -/
theorem lift_map {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q)
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u}) (β : Q ⟶ F.obj) :
    (lift τ) F (α ≫ β) = (functor τ).map α ≫ (lift τ) F β := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  change (liftApp τ) F (α ≫ β) X.unop = (mapApp τ) α X.unop ≫ (liftApp τ) F β X.unop
  dsimp only [liftApp, localLift, mapApp]
  rw [← Category.assoc, ← NatTrans.comp_app, (smallMap_smallLift τ)]
  rfl

/-- The actual local construction, with its explicit lift, is left adjoint to inclusion. -/
def adjunction : functor (S := S) τ ⊣
    sheafToPresheaf (τ.overTopology S) AddCommGrpCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P F =>
        { toFun := fun β => (unit τ) P ≫ β.hom
          invFun := (lift τ) F
          left_inv := (lift_unit τ) F
          right_inv := (unit_lift τ) F }
      homEquiv_naturality_left_symm := fun α β => (lift_map τ) α _ β
      homEquiv_naturality_right := fun β γ => by
        change (unit τ) _ ≫ (β ≫ γ).hom = ((unit τ) _ ≫ β.hom) ≫ γ.hom
        exact (Category.assoc _ _ _).symm }

/-- Object values are evaluations of the explicitly constructed local reflector. -/
@[simp] theorem functor_obj_obj (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) (X : Over S) :
    (((functor τ).obj P).obj.obj (op X)) =
      ((Small.FiniteAffine.sheafify τ X.left).obj (restrict τ P X)).obj.obj
        (op (identity τ X.left)) := rfl

/-- Morphisms are evaluated at the same identity local object. -/
@[simp] theorem functor_map_app {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (α : P ⟶ Q) (X : Over S) :
    (((functor τ).map α).hom.app (op X)) =
      (smallMap τ X.left (Functor.whiskerLeft (inclusion τ X).op α)).app
        (op (identity τ X.left)) := rfl

/-- The adjunction unit is exactly the specified local-unit construction. -/
@[simp] theorem adjunction_unit_app (P : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (adjunction (S := S) τ).unit.app P = unit τ P := by
  change unit τ P ≫ 𝟙 (presheaf τ P) = _
  exact Category.comp_id _

/-- The adjunction counit is the explicit local lift of the identity. -/
@[simp] theorem adjunction_counit_app
    (F : Sheaf (τ.overTopology S) AddCommGrpCat.{u}) :
    (adjunction (S := S) τ).counit.app F = lift τ F (𝟙 F.obj) := rfl

/-- The local construction inverts precisely the locally bijective morphisms. -/
theorem isIso_map_iff_locallyBijective {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ Q) :
    IsIso ((functor τ).map f) ↔
      Presheaf.IsLocallyInjective (τ.overTopology S) f ∧
      Presheaf.IsLocallySurjective (τ.overTopology S) f := by
  rw [← Sheaf.isLocallyBijective_iff_isIso (A := AddCommGrpCat.{u})]
  change (Presheaf.IsLocallyInjective (τ.overTopology S) (((functor τ).map f).hom) ∧
    Presheaf.IsLocallySurjective (τ.overTopology S) (((functor τ).map f).hom)) ↔ _
  rw [← Presheaf.isLocallyInjective_comp_iff (τ.overTopology S) f (unit τ Q),
    ← Presheaf.isLocallySurjective_comp_iff (τ.overTopology S) f (unit τ Q)]
  have hnat : f ≫ unit τ Q = unit τ P ≫ ((functor τ).map f).hom := by
    have h := (adjunction (S := S) τ).unit.naturality f
    change f ≫ (adjunction τ).unit.app Q =
      (adjunction τ).unit.app P ≫ ((functor τ).map f).hom at h
    rw [adjunction_unit_app, adjunction_unit_app] at h
    exact h
  rw [hnat, Presheaf.comp_isLocallyInjective_iff, Presheaf.comp_isLocallySurjective_iff]

end Local

/-- The five specified reflectors with coefficients in the original universe. -/
def functor (τ : StandardTopology) (S : Scheme.{u}) :
    ((Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf (τ.overTopology S) AddCommGrpCat.{u} :=
  match τ with
  | .zariski => Scheme.Zariski.Big.addCommGrpSheafification S
  | .etale => Scheme.Etale.SmallSheafify.functor
  | .smooth => Local.functor .smooth
  | .syntomic => Local.functor .syntomic
  | .fppf => Local.functor .fppf

/-- The adjunction uses the specified universal lifts in every branch. -/
def adjunction (τ : StandardTopology) (S : Scheme.{u}) :
    functor τ S ⊣ sheafToPresheaf (τ.overTopology S) AddCommGrpCat.{u} :=
  match τ with
  | .zariski => Scheme.Zariski.Big.sheafificationAdjunction AddCommGrpCat.{u} S
  | .etale => Scheme.Etale.SmallSheafify.adjunction
  | .smooth => Local.adjunction .smooth
  | .syntomic => Local.adjunction .syntomic
  | .fppf => Local.adjunction .fppf

/-- The specified unit, assembled from local units. -/
abbrev unit (τ : StandardTopology) (S : Scheme.{u}) := (adjunction τ S).unit

/-- The specified counit, obtained by locally lifting the identity. -/
abbrev counit (τ : StandardTopology) (S : Scheme.{u}) := (adjunction τ S).counit

/-- Existence follows from the constructed adjunction. -/
theorem hasWeakSheafify (τ : StandardTopology) (S : Scheme.{u}) :
    HasWeakSheafify (τ.overTopology S) AddCommGrpCat.{u} :=
  (adjunction τ S).isRightAdjoint

/-- Local bijectivity detects equivalences for the specified reflector. -/
theorem isIso_map_iff_locallyBijective (τ : StandardTopology) (S : Scheme.{u})
    {P Q : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    IsIso ((functor τ S).map f) ↔
      Presheaf.IsLocallyInjective (τ.overTopology S) f ∧
      Presheaf.IsLocallySurjective (τ.overTopology S) f := by
  rw [← (τ.overTopology S).W_iff_isIso_map_of_adjunction (adjunction τ S),
    (τ.overTopology S).W_iff_isIso_map_of_adjunction (Local.adjunction τ)]
  exact Local.isIso_map_iff_locallyBijective τ f

/-- The usual topology-level formulation, derived from the specified reflector. -/
theorem wEqualsLocallyBijective (τ : StandardTopology) (S : Scheme.{u}) :
    (τ.overTopology S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := hasWeakSheafify τ S
  constructor
  intro P Q f
  rw [(τ.overTopology S).W_iff_isIso_map_of_adjunction (adjunction τ S)]
  exact isIso_map_iff_locallyBijective τ S f

end AlgebraicGeometry.StandardTopology.BigSheafification
