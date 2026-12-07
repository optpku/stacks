module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GeometricPointSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.BaseChange

/-!
# Stalk comparison for étale lower shriek versus compactly supported fibre sections

If `f : X ⟶ Y` is separated and locally of finite type, the stalk of `f_! F`
at a geometric point `ȳ` compares with `H^0_c` of the restriction of `F` to the
geometric fibre `ȳ ×_Y X`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

-- Prefer the native hom-universe smallness instance over derived-site search.
attribute [local instance 3000] locallySmall_self
-- Use the same native pullback models as the global-section comparisons.
attribute [local instance 3000] hasLimitOfHasLimitsOfShape

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)

/-- The geometric fibre `X_ȳ = ȳ ×_Y X` as a scheme over the algebraically
closed field of `ȳ`. This is `Over.mk` of `pullback.fst ȳ.hom f`, i.e. the
same chosen representative as `Hom.geometricFiber`. -/
abbrev geometricFiberOverField : SchemeOverField ybar.K :=
  { left := pullback ybar.hom f, right := ⟨⟨⟩⟩, hom := pullback.fst ybar.hom f }

/-- The structure morphism of `geometricFiberOverField` is the first projection
of `ȳ ×_Y X`. -/
theorem geometricFiberOverField_hom :
    (geometricFiberOverField f ybar).hom = pullback.fst ybar.hom f := rfl

/-- The underlying scheme of `geometricFiberOverField` is the chosen pullback
`ȳ ×_Y X`. -/
theorem geometricFiberOverField_left :
    (geometricFiberOverField f ybar).left = pullback ybar.hom f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the spectrum of the source field of a geometric point, the identity
germ is an isomorphism for abelian sheaves in the original universe. Its inverse
restricts a pointed neighbourhood along its specified section. -/
def geometricPointAbelianSectionsStalkIso
    (F : Sheaf (Spec (.of ybar.K)).smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op (globalEtale (Spec (.of ybar.K)))) ≅
      ((idGeometricPoint ybar).toSmallEtalePoint.sheafFiber :
        _ ⥤ AddCommGrpCat.{u}).obj F := by
  let p := (idGeometricPoint ybar).toSmallEtalePoint
  let T := globalEtale (Spec (.of ybar.K))
  let e : p.fiber.obj T := Over.homMk (𝟙 _) (Category.comp_id _)
  let j (U : (Spec (.of ybar.K)).Etale) (x : p.fiber.obj U) : T ⟶ U :=
    MorphismProperty.Over.homMk x.left (Over.w x)
  have hn : ∀ {U V : (Spec (.of ybar.K)).Etale} (g : U ⟶ V)
      (x : p.fiber.obj U), F.obj.map g.op ≫ F.obj.map (j U x).op =
        F.obj.map (j V (p.fiber.map g x)).op := by
    intro U V g x
    rw [← F.obj.map_comp, ← op_comp]
    congr 2
  let r : p.presheafFiber.obj F.obj ⟶ F.obj.obj (op T) :=
    p.presheafFiberDesc (fun U x ↦ F.obj.map (j U x).op) (fun {_ _} g x ↦ hn g x)
  have hr (U : (Spec (.of ybar.K)).Etale) (x : p.fiber.obj U) :
      p.toPresheafFiber U x F.obj ≫ r = F.obj.map (j U x).op :=
    p.toPresheafFiber_presheafFiberDesc (fun U x ↦ F.obj.map (j U x).op) (fun {_ _} g x ↦ hn g x) U x
  refine ⟨p.toPresheafFiber T e F.obj, r, ?_, ?_⟩
  · change p.toPresheafFiber T e F.obj ≫ r = _
    rw [hr]
    have hj : j T e = 𝟙 T := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    rw [hj, op_id, F.obj.map_id]
  · apply p.presheafFiber_hom_ext
    intro U x
    change p.toPresheafFiber U x F.obj ≫ (r ≫ p.toPresheafFiber T e F.obj) =
      p.toPresheafFiber U x F.obj ≫ 𝟙 _
    rw [← Category.assoc, hr]
    have hx : p.fiber.map (j U x) e = x := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    have h := p.toPresheafFiber_w (j U x) e F.obj
    rw [hx] at h
    simpa only [Category.comp_id] using h

/-- The image of the identity geometric point under its defining morphism is
the original point; this transport only changes `id ≫ ybar.hom` to `ybar.hom`. -/
theorem idGeometricPoint_map_hom : (idGeometricPoint ybar).map ybar.hom = ybar := by
  rcases ybar with ⟨p, hclosed⟩
  rcases p with @⟨K, hK, h⟩
  letI := hK
  letI := hclosed
  change @GeometricPoint.of Y K hK hclosed (𝟙 _ ≫ h) =
    @GeometricPoint.of Y K hK hclosed h
  rw [Category.id_comp]

/-- Sections after inverse image to a geometric point identify with its stalk.
Both directions use the identity germ and the canonical inverse-image stalk
comparison, with no arbitrary isomorphism as input. -/
def geometricPointAbelianPullbackSectionsStalkIso
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (abelianPullbackAlong ybar.hom F).obj.obj
        (op (globalEtale (Spec (.of ybar.K)))) ≅
      (ybar.toSmallEtalePoint.sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj F :=
  geometricPointAbelianSectionsStalkIso ybar (abelianPullbackAlong ybar.hom F) ≪≫
    (pullbackSheafFiberIso ybar.hom (idGeometricPoint ybar) F).symm ≪≫
    eqToIso (congrArg (fun z : GeometricPoint Y ↦
      (z.toSmallEtalePoint.sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj F)
        (idGeometricPoint_map_hom ybar))

-- Keep the geometric lifts private while allowing their use in the public restriction map.
set_option backward.privateInPublic true in
/-- The scheme morphism from the geometric fibre `ȳ ×_Y X` to the base change
`X_U` of an étale object `U` of `Y` along `f`, induced by a lift of `ȳ` to
`U`. -/
private def geometricFiberToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    pullback ybar.hom f ⟶ ((smallEtalePullback f).obj U).left :=
  pullback.lift (pullback.fst ybar.hom f ≫ x.left) (pullback.snd ybar.hom f) (by
    calc
      (pullback.fst ybar.hom f ≫ x.left) ≫ U.hom =
          pullback.fst ybar.hom f ≫ (x.left ≫ U.hom) := Category.assoc _ _ _
      _ = pullback.fst ybar.hom f ≫ ybar.hom :=
        congrArg (fun lift ↦ pullback.fst ybar.hom f ≫ lift) (Over.w x)
      _ = pullback.snd ybar.hom f ≫ f := pullback.condition)

set_option backward.privateInPublic true in
/-- The morphism of small-étale objects of the geometric fibre from the identity
object to the base change of `U` along the fibre inclusion `X_ȳ ⟶ X`. -/
private def geometricFiberIdentityToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (MorphismProperty.Over.mk _ (𝟙 (pullback ybar.hom f)) inferInstance :
        (pullback ybar.hom f).Etale) ⟶
      (smallEtalePullback (pullback.snd ybar.hom f)).obj
        ((smallEtalePullback f).obj U) :=
  MorphismProperty.Over.homMk
    (pullback.lift (geometricFiberToBaseChange f ybar x) (𝟙 (pullback ybar.hom f))
      (by
        change geometricFiberToBaseChange f ybar x ≫ pullback.snd U.hom f =
          𝟙 (pullback ybar.hom f) ≫ pullback.snd ybar.hom f
        exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
    (by exact pullback.lift_snd _ _ _)

/-- The fibre over a pointed neighbourhood is the base change of that
neighbourhood's source scheme. -/
private theorem isPullback_geometricFiberToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    IsPullback (geometricFiberToBaseChange f ybar x) (pullback.fst ybar.hom f)
      (pullback.fst U.hom f) x.left := by
  apply IsPullback.of_right _ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback U.hom f).flip
  simp only [pullback.lift_snd]
  have hx : x.left ≫ U.hom = ybar.hom := Over.w x
  change IsPullback (pullback.snd ybar.hom f) (pullback.fst ybar.hom f)
    f (x.left ≫ U.hom)
  exact (congrArg (fun b : Spec (.of ybar.K) ⟶ Y =>
    IsPullback (pullback.snd ybar.hom f) (pullback.fst ybar.hom f) f b) hx).mpr
      (IsPullback.of_hasPullback ybar.hom f).flip

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The lift from the identity object commutes with a pointed neighbourhood map. -/
private theorem geometricFiberIdentityToBaseChange_naturality {U V : Y.Etale}
    (g : U ⟶ V) (x : (toSmallEtalePoint ybar).fiber.obj U) :
    geometricFiberIdentityToBaseChange f ybar x ≫
        (smallEtalePullback (pullback.snd ybar.hom f)).map
          ((smallEtalePullback f).map g) =
      geometricFiberIdentityToBaseChange f ybar
        ((toSmallEtalePoint ybar).fiber.map g x) := by
  apply (MorphismProperty.Over.forget @Etale ⊤ (pullback ybar.hom f) ⋙
    Over.forget (pullback ybar.hom f)).map_injective
  change (geometricFiberIdentityToBaseChange f ybar x).left ≫
      ((smallEtalePullback (pullback.snd ybar.hom f)).map
        ((smallEtalePullback f).map g)).left =
    (geometricFiberIdentityToBaseChange f ybar
      ((toSmallEtalePoint ybar).fiber.map g x)).left
  have hx : ((toSmallEtalePoint ybar).fiber.map g x).left = x.left ≫ g.left := rfl
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp [geometricFiberIdentityToBaseChange, geometricFiberToBaseChange,
        MorphismProperty.Over.pullback_map_left, Category.assoc, hx]
  · simp [geometricFiberIdentityToBaseChange,
      MorphismProperty.Over.pullback_map_left, Category.assoc]

variable [IsSeparated f] [LocallyOfFiniteType f]

/-- The structure morphism of the geometric fibre is separated, as a base change
of the separated morphism `f`. -/
theorem isSeparated_geometricFiberOverField_hom :
    IsSeparated (geometricFiberOverField f ybar).hom :=
  MorphismProperty.pullback_fst ybar.hom f (inferInstance : IsSeparated f)

/-- The structure morphism of the geometric fibre is locally of finite type, as a
base change of `f`. -/
theorem locallyOfFiniteType_geometricFiberOverField_hom :
    LocallyOfFiniteType (geometricFiberOverField f ybar).hom :=
  MorphismProperty.pullback_fst ybar.hom f (inferInstance : LocallyOfFiniteType f)

-- The geometric lift remains private; only its composite defining restriction is public.
set_option backward.privateInPublic true in
/-- Component of the abelian comparison on an étale neighbourhood of `ȳ`: pull a
section of `f_* F` on `U` back to a global section of `F|_{X_ȳ}`. -/
def etaleAbelianPushforwardSectionToGeometricFiberSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    ((smallEtalePushforwardAb f).obj F).obj.obj (op U) ⟶
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) :=
  ((((smallEtalePullback (pullback.snd ybar.hom f)).sheafAdjunctionContinuous
          AddCommGrpCat.{u} X.smallEtaleTopology
          (pullback ybar.hom f).smallEtaleTopology).unit.app F).hom.app
      (op ((smallEtalePullback f).obj U))) ≫
    ((smallEtalePullback (pullback.snd ybar.hom f)).sheafPushforwardContinuousObjObjIso
        AddCommGrpCat.{u} (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        ((smallEtalePullback f).obj U)).hom ≫
    (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.map
      (op (geometricFiberIdentityToBaseChange f ybar x))

set_option backward.privateInPublic true in
/-- The neighbourhood comparison is the actual section pullback used by the
support inclusion theorem. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x =
      abelianSheafSectionPullback (pullback.snd ybar.hom f) F
        ((smallEtalePullback f).obj U) (globalEtale (pullback ybar.hom f))
        (geometricFiberIdentityToBaseChange f ybar x) := by
  rfl

/-- Restriction to the geometric fibre commutes with morphisms of pointed
étale neighbourhoods. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U V : Y.Etale}
    (g : U ⟶ V) (x : (toSmallEtalePoint ybar).fiber.obj U) :
    ((smallEtalePushforwardAb f).obj F).obj.map g.op ≫
        etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x =
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F V
        ((toSmallEtalePoint ybar).fiber.map g x) := by
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback,
    etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback]
  change F.obj.map ((smallEtalePullback f).map g).op ≫ _ = _
  rw [abelianSheafSectionPullback_naturality]
  exact congrArg
    (abelianSheafSectionPullback (pullback.snd ybar.hom f) F
      ((smallEtalePullback f).obj V) (globalEtale (pullback ybar.hom f)))
    (geometricFiberIdentityToBaseChange_naturality f ybar g x)

/-- Restriction of neighbourhood sections descends to a canonical morphism
from the geometric stalk of the abelian direct image to global sections on
the geometric fibre. -/
def etaleAbelianPushforwardStalkToGeometricFiberSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj ((smallEtalePushforwardAb f).obj F) ⟶
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) :=
  (toSmallEtalePoint ybar).presheafFiberDesc
    (fun U x ↦
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x)
    (fun {_ _} g x ↦
      etaleAbelianPushforwardSectionToGeometricFiberSections_naturality f ybar F g x)

/-- The abelian `f_*` comparison is fibre descent of restriction along
`X_ȳ ⟶ X_U` for étale neighbourhoods `U` of `ȳ`. -/
theorem etaleAbelianPushforwardStalkToGeometricFiberSections_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (toSmallEtalePoint ybar).toPresheafFiber U x
          ((smallEtalePushforwardAb f).obj F).obj ≫
        etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F =
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x := by
  exact (toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc _ _ U x

/-- The ordinary base-change mate, evaluated at the geometric point, gives
a stalk-to-fibre-sections map. All transports are the specified identity-germ,
inverse-image-stalk and global-étale pullback comparisons. -/
def etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
        ((smallEtalePushforwardAb f).obj F) ⟶
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) :=
  (geometricPointAbelianPullbackSectionsStalkIso ybar
      ((smallEtalePushforwardAb f).obj F)).inv ≫
    ((sheafSections (Spec (.of ybar.K)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (globalEtale (Spec (.of ybar.K))))).map
        ((underivedBaseChange f ybar.hom (pullback.fst ybar.hom f)
          (pullback.snd ybar.hom f) (IsPullback.of_hasPullback ybar.hom f).flip).app F) ≫
    ((abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.mapIso
      (globalEtalePullbackIso (pullback.fst ybar.hom f)).symm.op).hom

/-- The map obtained from the base-change mate is the actual restriction of
neighbourhood sections used to define the stalk comparison. This identity is
independent of properness. -/
theorem etaleAbelianPushforwardStalkToGeometricFiberSections_eq_baseChange
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F =
      etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange f ybar F := by
  sorry

end

section ProperStalkComparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)

/-- The identity-chart component of the specified proper abelian base-change
mate is invertible, by functoriality of evaluation on sheaves. -/
theorem etaleAbelianProperBaseChangeSections_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    IsIso (((sheafSections (Spec (.of ybar.K)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (globalEtale (Spec (.of ybar.K))))).map
        ((underivedBaseChange f ybar.hom (pullback.fst ybar.hom f)
          (pullback.snd ybar.hom f) (IsPullback.of_hasPullback ybar.hom f).flip).app F)) := by
  letI := proper_underivedBaseChange_isIso f ybar.hom (pullback.fst ybar.hom f)
    (pullback.snd ybar.hom f) (IsPullback.of_hasPullback ybar.hom f).flip F
  exact Functor.map_isIso
    ((sheafSections (Spec (.of ybar.K)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (globalEtale (Spec (.of ybar.K)))))
    ((underivedBaseChange f ybar.hom (pullback.fst ybar.hom f)
      (pullback.snd ybar.hom f) (IsPullback.of_hasPullback ybar.hom f).flip).app F)

/-- The proper base-change comparison as the composite of the specified
geometric-point, mate-evaluation, and identity-chart isomorphisms. The middle
inverse is the unique inverse of the specified ordinary proper mate. -/
def etaleAbelianProperPushforwardStalkIsoViaBaseChange
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
        ((smallEtalePushforwardAb f).obj F) ≅
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) := by
  exact (geometricPointAbelianPullbackSectionsStalkIso ybar
      ((smallEtalePushforwardAb f).obj F)).symm ≪≫
    ((sheafSections (Spec (.of ybar.K)).smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (globalEtale (Spec (.of ybar.K))))).mapIso
        (proper_underivedBaseChangeIso f ybar.hom (pullback.fst ybar.hom f)
          (pullback.snd ybar.hom f) (IsPullback.of_hasPullback ybar.hom f).flip F) ≪≫
    (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.mapIso
      (globalEtalePullbackIso (pullback.fst ybar.hom f)).symm.op

/-- The composite proper isomorphism has exactly the specified mate-based
comparison as its forward map. -/
theorem etaleAbelianProperPushforwardStalkIsoViaBaseChange_hom
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    (etaleAbelianProperPushforwardStalkIsoViaBaseChange f ybar F).hom =
      etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange f ybar F := rfl

/-- Evaluation of the ordinary proper base-change mate gives an invertible
stalk-to-sections map before identifying it with restriction of germs. -/
theorem etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange_isIso_of_isProper
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    IsIso (etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange f ybar F) := by
  rw [← etaleAbelianProperPushforwardStalkIsoViaBaseChange_hom f ybar F]
  exact (etaleAbelianProperPushforwardStalkIsoViaBaseChange f ybar F).isIso_hom

/-- For a proper morphism, the specified restriction map from the pushforward
stalk to geometric-fibre sections is invertible. The proof uses ordinary proper
base change, and does not use a lower-shriek comparison. -/
theorem etaleAbelianPushforwardStalkToGeometricFiberSections_isIso_of_isProper
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    IsIso (etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F) := by
  rw [etaleAbelianPushforwardStalkToGeometricFiberSections_eq_baseChange]
  exact etaleAbelianPushforwardStalkToGeometricFiberSectionsViaBaseChange_isIso_of_isProper
    f ybar F

/-- Proper stalk comparison with forward map equal to the specified restriction
map, retaining `AddCommGrpCat.{u}` as coefficients. -/
def etaleAbelianProperPushforwardStalkIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
        ((smallEtalePushforwardAb f).obj F) ≅
      (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.obj
        (op (globalEtale (pullback ybar.hom f))) :=
  @asIso _ _ _ _ (etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F)
    (etaleAbelianPushforwardStalkToGeometricFiberSections_isIso_of_isProper f ybar F)

/-- The proper comparison has the original canonical map as its forward map. -/
@[simp]
theorem etaleAbelianProperPushforwardStalkIso_hom
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f] :
    (etaleAbelianProperPushforwardStalkIso f ybar F).hom =
      etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F := rfl

/-- The proper comparison sends a neighbourhood germ to its actual pullback
section on the geometric fibre. -/
theorem etaleAbelianProperPushforwardStalkIso_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f]
    (U : Y.Etale) (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (toSmallEtalePoint ybar).toPresheafFiber U x ((smallEtalePushforwardAb f).obj F).obj ≫
        (etaleAbelianProperPushforwardStalkIso f ybar F).hom =
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x :=
  etaleAbelianPushforwardStalkToGeometricFiberSections_apply f ybar F U x

set_option backward.isDefEq.respectTransparency false in
/-- The inverse proper comparison takes a restricted neighbourhood section back
to the germ of the original section. -/
theorem etaleAbelianProperPushforwardStalkIso_section
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) [IsProper f]
    (U : Y.Etale) (x : (toSmallEtalePoint ybar).fiber.obj U) :
    etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x ≫
        (etaleAbelianProperPushforwardStalkIso f ybar F).inv =
      (toSmallEtalePoint ybar).toPresheafFiber U x ((smallEtalePushforwardAb f).obj F).obj := by
  rw [← etaleAbelianProperPushforwardStalkIso_germ f ybar F U x,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ProperStalkComparison

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)
variable [IsSeparated f] [LocallyOfFiniteType f]

/-- Restricting a properly supported neighbourhood section to the geometric
fibre has compact support, by stability of proper supports under base change. -/
theorem hasCompactSupport_etaleAbelianPushforwardSectionToGeometricFiberSections
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) (σ : compactSupportSections f F U) :
    HasCompactSupport (X := geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x σ.val) := by
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback]
  letI hU : LocallyOfFiniteType (pullback.fst U.hom f) :=
    MorphismProperty.pullback_fst U.hom f (inferInstance : LocallyOfFiniteType f)
  refine hasCompactSupport_sectionPullback (X := geometricFiberOverField f ybar)
    (pullback.snd ybar.hom f) F ((smallEtalePullback f).obj U)
    (geometricFiberIdentityToBaseChange f ybar x) (pullback.fst U.hom f)
    (hq := hU) x.left ?_ σ.val σ.property
  have ha : (geometricFiberIdentityToBaseChange f ybar x).left ≫
      pullback.fst ((smallEtalePullback f).obj U).hom (pullback.snd ybar.hom f) =
      geometricFiberToBaseChange f ybar x := pullback.lift_fst _ _ _
  exact (congrArg (fun a : pullback ybar.hom f ⟶ ((smallEtalePullback f).obj U).left =>
    IsPullback a (pullback.fst ybar.hom f) (pullback.fst U.hom f) x.left) ha).mpr
      (isPullback_geometricFiberToBaseChange f ybar x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a properly supported neighbourhood representative, the ordinary stalk
comparison after the lower-shriek inclusion is restriction of that section. -/
theorem etaleAbelianPushforwardStalkToGeometricFiberSections_lowerShriek_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (toSmallEtalePoint ybar).toPresheafFiber U x ((etaleLowerShriek f).obj F).obj ≫
        ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekι f).app F) ≫
        etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F =
      ((etaleLowerShriekι f).app F).hom.app (op U) ≫
        etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x := by
  change (toSmallEtalePoint ybar).toPresheafFiber U x
      ((etaleLowerShriek f).obj F).obj ≫
    (toSmallEtalePoint ybar).presheafFiber.map ((etaleLowerShriekι f).app F).hom ≫ _ = _
  rw [← Category.assoc, (toSmallEtalePoint ybar).toPresheafFiber_naturality,
    Category.assoc, etaleAbelianPushforwardStalkToGeometricFiberSections_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison `c_ȳ` sends stalks of `f_! F` into compactly supported
global sections on the geometric fibre. -/
theorem mem_globalSectionsCompactSupport_etaleLowerShriekStalk
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj ((etaleLowerShriek f).obj F)) :
    (etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F).hom
        ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekι f).app F)).hom σ) ∈
      globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  obtain ⟨U, x, τ, rfl⟩ := (toSmallEtalePoint ybar).toPresheafFiber_jointly_surjective
    (P := ((etaleLowerShriek f).obj F).obj) σ
  have heq := ConcreteCategory.congr_hom
    (etaleAbelianPushforwardStalkToGeometricFiberSections_lowerShriek_apply
      f ybar F U x) τ
  change (etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F)
      ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekι f).app F))
        ((toSmallEtalePoint ybar).toPresheafFiber U x
          ((etaleLowerShriek f).obj F).obj τ)) =
    etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x τ.val at heq
  change HasCompactSupport (X := geometricFiberOverField f ybar) _ _
  rw [heq]
  exact hasCompactSupport_etaleAbelianPushforwardSectionToGeometricFiberSections
    f ybar F U x τ

/-- Canonical comparison `(f_! F)_ȳ ⟶ H^0_c(X_ȳ, F|_{X_ȳ})`, obtained by
restricting `c_ȳ` along the inclusion `f_! ⟶ f_*`. -/
def etaleLowerShriekStalkToCompactSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj ((etaleLowerShriek f).obj F) ⟶
      AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :=
  AddCommGrpCat.ofHom
    (((etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F).hom.comp
        (((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekι f).app F)).hom).codRestrict
      (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
        (abelianPullbackAlong (pullback.snd ybar.hom f) F))
      (mem_globalSectionsCompactSupport_etaleLowerShriekStalk f ybar F))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a neighbourhood representative, the compact-support comparison is the
actual pullback section, with the compact-support certificate forgotten. -/
theorem etaleLowerShriekStalkToCompactSupport_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) (σ : compactSupportSections f F U) :
    (etaleLowerShriekStalkToCompactSupport f ybar F
      ((toSmallEtalePoint ybar).toPresheafFiber U x
        ((etaleLowerShriek f).obj F).obj σ)).val =
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x σ.val := by
  exact ConcreteCategory.congr_hom
    (etaleAbelianPushforwardStalkToGeometricFiberSections_lowerShriek_apply
      f ybar F U x) σ

/-- The compact-support comparison fits in a commutative square with
`etaleLowerShriekι` and the inclusion of `H^0_c` into global sections. -/
theorem etaleLowerShriekStalkToCompactSupport_comp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekStalkToCompactSupport f ybar F ≫
        AddCommGrpCat.ofHom
          (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
            (abelianPullbackAlong (pullback.snd ybar.hom f) F)).subtype =
      ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map ((etaleLowerShriekι f).app F) ≫
        etaleAbelianPushforwardStalkToGeometricFiberSections f ybar F := by
  rfl

/-- The comparison `(f_! F)_ȳ ⟶ H^0_c(X_ȳ, F|_{X_ȳ})` is an isomorphism. -/
theorem etaleLowerShriekStalkToCompactSupport_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (etaleLowerShriekStalkToCompactSupport f ybar F) :=
  sorry

end

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

/-- For a separated, locally finite-type morphism, the stalk of direct image
with proper support is canonically isomorphic to compactly supported global
sections on the geometric fibre. -/
def etaleLowerShriekStalkCompactSupportIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj ((etaleLowerShriek f).obj F) ≅
      AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :=
  @asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
    (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)

/-- The forward map of `etaleLowerShriekStalkCompactSupportIso` is the
compact-support stalk comparison. -/
theorem etaleLowerShriekStalkCompactSupportIso_hom
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekStalkCompactSupportIso f ybar F).hom =
      etaleLowerShriekStalkToCompactSupport f ybar F := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Successive section pullbacks use the specified inverse-image composition
comparison and the corresponding comparison of the pullback charts. -/
private theorem sectionPullback_comp {A B C : Scheme.{u}}
    (g : B ⟶ A) (h : C ⟶ B) (d : C ⟶ A) (hd : h ≫ g = d)
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (U : A.Etale) (V : B.Etale) (W : C.Etale)
    (a : V ⟶ (smallEtalePullback g).obj U)
    (b : W ⟶ (smallEtalePullback h).obj V) :
    abelianSheafSectionPullback g F U V a ≫
        abelianSheafSectionPullback h (abelianPullbackAlong g F) V W b ≫
        ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) ≫
        ((eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) hd)).hom.app F).hom.app
          (op W) =
      abelianSheafSectionPullback d F U W
        (b ≫ (smallEtalePullback h).map a ≫
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g d hd.symm).inv.app U) := by
  letI : LocallySmall.{u} A.Etale := locallySmall_self _
  letI : LocallySmall.{u} B.Etale := locallySmall_self _
  letI : LocallySmall.{u} C.Etale := locallySmall_self _
  subst d
  let adjg := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology B.smallEtaleTopology
  let adjh := (smallEtalePullback h).sheafAdjunctionContinuous AddCommGrpCat.{u}
    B.smallEtaleTopology C.smallEtaleTopology
  let adjd := (smallEtalePullback (h ≫ g)).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology C.smallEtaleTopology
  let siteIso : smallEtalePullback g ⋙ smallEtalePullback h ≅
      smallEtalePullback (h ≫ g) :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).symm
  have hu := unit_conjugateEquiv_symm adjd (adjg.comp adjh)
    (Functor.sheafPushforwardContinuousComp' siteIso
      AddCommGrpCat.{u} A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology).inv F
  rw [Adjunction.comp_unit_app] at hu
  have hc := congrArg (fun t => t.hom.app (op U)) hu
  change (adjd.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).inv.app U).op =
    (adjg.unit.app F).hom.app (op U) ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app
        (op ((smallEtalePullback g).obj U)) ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj ((smallEtalePullback g).obj U))) at hc
  have hn := (adjh.unit.app (abelianPullbackAlong g F)).hom.naturality a.op
  have hib := (((etaleAbelianSheafPullback_comp g h).app F).hom).hom.naturality b.op
  letI : ∀ V : C.Etale, Mono
      (((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op V)) := by
    intro V
    let e := (etaleAbelianSheafPullback_comp g h).app F
    letI : IsIso ((sheafToPresheaf C.smallEtaleTopology AddCommGrpCat.{u}).map e.hom) := by
      exact Functor.map_isIso _ _
    letI : IsIso (((sheafToPresheaf C.smallEtaleTopology AddCommGrpCat.{u}).map e.hom).app (op V)) :=
      NatIso.isIso_app_of_isIso _ _
    change Mono (((sheafToPresheaf C.smallEtaleTopology AddCommGrpCat.{u}).map e.hom).app (op V))
    exact ConcreteCategory.mono_of_injective _
      (ConcreteCategory.bijective_of_isIso _).injective
  have hia := (((etaleAbelianSheafPullback_comp g h).app F).hom).hom.naturality
    ((smallEtalePullback h).map a).op
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id,
    abelianSheafSectionPullback, Category.assoc]
  change (adjg.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong g F).obj.map a.op ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op V) ≫
      (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map b.op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) =
    (adjd.unit.app F).hom.app (op U) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map
        (b ≫ (smallEtalePullback h).map a ≫
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) h g).inv.app U).op
  change (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map b.op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app (op W) =
    ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj V)) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map b.op at hib
  change (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map
      ((smallEtalePullback h).map a).op ≫
      ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj V)) =
    ((etaleAbelianSheafPullback_comp g h).app F).hom.hom.app
        (op ((smallEtalePullback h).obj ((smallEtalePullback g).obj U))) ≫
      (abelianPullbackAlong (h ≫ g) F).obj.map ((smallEtalePullback h).map a).op at hia
  change (abelianPullbackAlong g F).obj.map a.op ≫
      (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op V) =
    (adjh.unit.app (abelianPullbackAlong g F)).hom.app (op ((smallEtalePullback g).obj U)) ≫
      (abelianPullbackAlong h (abelianPullbackAlong g F)).obj.map
        ((smallEtalePullback h).map a).op at hn
  rw [reassoc_of% hn, hib, reassoc_of% hia, ← reassoc_of% hc]
  simp only [op_comp, Functor.map_comp, Category.assoc]

section GeometricFiberSectionSquare

variable {X' Y' : Scheme.{u}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (ybar' : GeometricPoint Y')

omit [IsSeparated f] [LocallyOfFiniteType f] in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling a neighbourhood section to the geometric fibre commutes with
cartesian base change, with the specified chart and coefficient comparisons. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_baseChange
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint (ybar'.map g)).fiber.obj U) :
    etaleAbelianPushforwardSectionToGeometricFiberSections f (ybar'.map g) F U x ≫
        geometricFiberBaseChangeSections f g f' g' h_cart ybar' F =
      abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U))
        ((smallEtalePullbackSquare f g f' g' h_cart).hom.app U) ≫
      etaleAbelianPushforwardSectionToGeometricFiberSections f' ybar'
        (abelianPullbackAlong g' F) ((smallEtalePullback g).obj U)
        ((smallEtaleInverseImage_comapFiberInv g ybar').app U x) := by
  let e := Hom.geometricFiberBaseChangeIso f g f' g' h_cart ybar'
  let p := pullback.snd (ybar'.map g).hom f
  let q := pullback.snd ybar'.hom f'
  let W := globalEtale (pullback ybar'.hom f')
  let V := globalEtale (pullback (ybar'.map g).hom f)
  let a := geometricFiberIdentityToBaseChange f (ybar'.map g) x
  let b := (globalEtalePullbackIso e.hom).inv
  let c := (smallEtalePullbackSquare f g f' g' h_cart).hom.app U
  let d := geometricFiberIdentityToBaseChange f' ybar'
    ((smallEtaleInverseImage_comapFiberInv g ybar').app U x)
  have he : e.hom ≫ p = q ≫ g' :=
    Hom.geometricFiberBaseChangeIso_hom_toX f g f' g' h_cart ybar'
  have hb₁ : b.left ≫ pullback.fst (𝟙 _) e.hom = e.hom :=
    geometricFiberBaseChangeGlobalEtale_fst f g f' g' h_cart ybar'
  have hb₂ : b.left ≫ pullback.snd (𝟙 _) e.hom = 𝟙 _ := b.w
  have hc₁ : c.left ≫ pullback.fst (pullback.snd U.hom f) g' ≫
      pullback.fst U.hom f =
      pullback.fst (pullback.snd U.hom g) f' ≫ pullback.fst U.hom g :=
    smallEtalePullbackSquare_hom_app_fst_fst f g f' g' h_cart U
  have hc₂ : c.left ≫ pullback.fst (pullback.snd U.hom f) g' ≫
      pullback.snd U.hom f = pullback.snd (pullback.snd U.hom g) f' ≫ g' := by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (fun t => t ≫ g') c.w
  have hx : ((smallEtaleInverseImage_comapFiberInv g ybar').app U x).left ≫
      pullback.fst U.hom g = x.left :=
    smallEtaleInverseImage_comapFiberInv_fst g ybar' U x
  have hc :
      b ≫ (smallEtalePullback e.hom).map a ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
          e.hom p (q ≫ g') he.symm).inv.app ((smallEtalePullback f).obj U) =
      d ≫ (smallEtalePullback q).map c ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
          q g').inv.app ((smallEtalePullback f).obj U) := by
    apply (MorphismProperty.Over.forget @Etale ⊤ _ ⋙ Over.forget _).map_injective
    change b.left ≫ ((smallEtalePullback e.hom).map a).left ≫
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
          e.hom p (q ≫ g') he.symm).inv.app ((smallEtalePullback f).obj U)).left =
      d.left ≫ ((smallEtalePullback q).map c).left ≫
        ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
          q g').inv.app ((smallEtalePullback f).obj U)).left
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [a, d, p, q, geometricFiberIdentityToBaseChange,
          geometricFiberToBaseChange, MorphismProperty.Over.pullback_map_left,
          MorphismProperty.Over.pullbackComp_inv_app_left, Category.assoc,
          hc₁, reassoc_of% hc₁, hc₂, reassoc_of% hc₂, hx, reassoc_of% hx,
          hb₁, reassoc_of% hb₁, hb₂, reassoc_of% hb₂, e,
          Hom.geometricFiberToPoint, Hom.geometricFiberToX]
      exact congrArg (fun t => pullback.fst ybar'.hom f' ≫ t) hx.symm
    · simp [a, c, d, p, q, V, W, geometricFiberIdentityToBaseChange,
        MorphismProperty.Over.pullback_map_left,
        MorphismProperty.Over.pullbackComp_inv_app_left, Category.assoc,
        hb₂, reassoc_of% hb₂]
  change abelianSheafSectionPullback p F ((smallEtalePullback f).obj U) V a ≫
      abelianSheafSectionPullback e.hom (abelianPullbackAlong p F) V W b ≫
      (geometricFiberBaseChangeSheafIso f g f' g' h_cart ybar' F).hom.hom.app (op W) =
    abelianSheafSectionPullback g' F ((smallEtalePullback f).obj U)
      ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) c ≫
      abelianSheafSectionPullback q (abelianPullbackAlong g' F)
        ((smallEtalePullback f').obj ((smallEtalePullback g).obj U)) W d
  exact geometricFiberBaseChangeSheafIso_sectionPullback f g f' g' h_cart ybar' F U a d hc

end GeometricFiberSectionSquare

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a morphism out of an open restriction using its adjoint unit.
Keeping the morphism abstract avoids unfolding the chosen inverse-image functor. -/
private theorem restrictionUnit_app {A B : Scheme.{u}} (j : B ⟶ A) [IsOpenImmersion j]
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf B.smallEtaleTopology AddCommGrpCat.{u})
    (α : (etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F ⟶ G)
    (η : F ⟶ (smallEtalePushforwardAb j).obj G)
    (h : (((etaleOpenImmersionSiteAdj j).sheafPushforwardContinuous
        B.smallEtaleTopology A.smallEtaleTopology).unit.app F) ≫
        (smallEtalePushforwardAb j).map α = η) (U : B.Etale) :
    α.hom.app (op U) = η.hom.app (op ((etaleRestriction j).obj U)) ≫
      G.obj.map ((etaleOpenImmersionSiteAdj j).unit.app U).op := by
  have hc := congrArg (fun t => t.hom.app (op ((etaleRestriction j).obj U))) h
  change F.obj.map ((etaleOpenImmersionSiteAdj j).counit.app
      ((etaleRestriction j).obj U)).op ≫
      α.hom.app (op ((smallEtalePullback j).obj ((etaleRestriction j).obj U))) =
    η.hom.app (op ((etaleRestriction j).obj U)) at hc
  have hn := α.hom.naturality ((etaleOpenImmersionSiteAdj j).unit.app U).op
  change F.obj.map ((etaleRestriction j).map
      ((etaleOpenImmersionSiteAdj j).unit.app U)).op ≫ α.hom.app (op U) =
    α.hom.app (op ((smallEtalePullback j).obj ((etaleRestriction j).obj U))) ≫
      G.obj.map ((etaleOpenImmersionSiteAdj j).unit.app U).op at hn
  rw [← hc, Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, ← op_comp]
  have ht := (etaleOpenImmersionSiteAdj j).left_triangle_components U
  calc
    _ = 𝟙 _ ≫ α.hom.app (op U) := (Category.id_comp _).symm
    _ = F.obj.map (𝟙 (op ((etaleRestriction j).obj U))) ≫ α.hom.app (op U) :=
      congrArg (fun t => t ≫ α.hom.app (op U)) (F.obj.map_id _).symm
    _ = _ := (congrArg (fun t : (etaleRestriction j).obj U ⟶ (etaleRestriction j).obj U =>
      F.obj.map t.op ≫ α.hom.app (op U)) ht).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an open chart, the restriction/inverse-image comparison is the unit
followed by the chart of the site adjunction. -/
private theorem restrictionIso_hom {A B : Scheme.{u}} (j : B ⟶ A) [IsOpenImmersion j]
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) (U : B.Etale) :
    (etaleRestrictionSheafIsoPullback_app j F).hom.hom.app (op U) =
      abelianSheafSectionPullback j F ((etaleRestriction j).obj U) U
        ((etaleOpenImmersionSiteAdj j).unit.app U) := by
  let adjr := (etaleOpenImmersionSiteAdj j).sheafPushforwardContinuous
    B.smallEtaleTopology A.smallEtaleTopology (E := AddCommGrpCat.{u})
  let adjp := (smallEtalePullback j).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology B.smallEtaleTopology
  exact restrictionUnit_app j F (abelianPullbackAlong j F)
    (etaleRestrictionSheafIsoPullback_app j F).hom (adjp.unit.app F)
    (Adjunction.unit_leftAdjointUniq_hom_app adjr adjp F) U

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Section pullback is natural in the coefficient sheaf. -/
private theorem sectionPullback_map {A B : Scheme.{u}} (g : B ⟶ A)
    {F G : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ G)
    (U : A.Etale) (V : B.Etale) (a : V ⟶ (smallEtalePullback g).obj U) :
    abelianSheafSectionPullback g F U V a ≫
        ((etaleAbelianSheafPullback g).map α).hom.app (op V) =
      α.hom.app (op U) ≫ abelianSheafSectionPullback g G U V a := by
  let adj := (smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    A.smallEtaleTopology B.smallEtaleTopology
  have hn := congrArg (fun t => t.hom.app (op U)) (adj.unit.naturality α)
  change α.hom.app (op U) ≫ (adj.unit.app G).hom.app (op U) =
    (adj.unit.app F).hom.app (op U) ≫
      ((etaleAbelianSheafPullback g).map α).hom.app (op ((smallEtalePullback g).obj U)) at hn
  dsimp only [abelianSheafSectionPullback]
  rw [Category.assoc, (((etaleAbelianSheafPullback g).map α).hom.naturality a.op),
    ← Category.assoc, ← hn, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified stalk comparison respects coefficient isomorphisms. -/
theorem etaleLowerShriekStalkToCompactSupport_mapIso
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F ≅ G) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriek f).map α.hom) ≫
      etaleLowerShriekStalkToCompactSupport f ybar G =
    etaleLowerShriekStalkToCompactSupport f ybar F ≫
      AddCommGrpCat.ofHom (globalSectionsCompactSupportMapIso
        (geometricFiberOverField f ybar)
        ((etaleAbelianSheafPullback (pullback.snd ybar.hom f)).mapIso α)) := by
  apply AddCommGrpCat.ext
  intro σ
  obtain ⟨U, x, τ, rfl⟩ := (toSmallEtalePoint ybar).toPresheafFiber_jointly_surjective
    (P := ((etaleLowerShriek f).obj F).obj) σ
  apply Subtype.ext
  have hn := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_naturality
      ((etaleLowerShriek f).map α.hom).hom U x) τ
  simp only [AddCommGrpCat.comp_apply] at hn
  change (etaleLowerShriekStalkToCompactSupport f ybar G
    (((toSmallEtalePoint ybar).presheafFiber.map
      ((etaleLowerShriek f).map α.hom).hom)
      ((toSmallEtalePoint ybar).toPresheafFiber U x
        ((etaleLowerShriek f).obj F).obj τ))).val =
      (globalSectionsCompactSupportMapIso (geometricFiberOverField f ybar)
        ((etaleAbelianSheafPullback (pullback.snd ybar.hom f)).mapIso α)
        (etaleLowerShriekStalkToCompactSupport f ybar F
          ((toSmallEtalePoint ybar).toPresheafFiber U x
            ((etaleLowerShriek f).obj F).obj τ))).val
  rw [hn, etaleLowerShriekStalkToCompactSupport_apply,
    globalSectionsCompactSupportMapIso_apply,
    etaleLowerShriekStalkToCompactSupport_apply]
  have h := ConcreteCategory.congr_hom
    (sectionPullback_map (pullback.snd ybar.hom f) α.hom
      ((smallEtalePullback f).obj U) (globalEtale (pullback ybar.hom f))
      (geometricFiberIdentityToBaseChange f ybar x)) τ.val
  exact h.symm

/-- Reverse equality transport before evaluating any inverse-image functor. -/
private theorem eqToIso_congrArg_symm {C : Type*} [Category C] {T : Type*}
    (L : T → C) {x y : T} (h : x = y) :
    (eqToIso (congrArg L h.symm)).symm = eqToIso (congrArg L h) := by
  cases h
  rfl

/-- Invert a composite comparison before taking any sheaf component. -/
private theorem iso_square_inv_comp {E : Type*} [Category E] {A B C D : E}
    (c : A ≅ B) (q : B ≅ C) (d : D ≅ C) :
    (c ≪≫ q ≪≫ d.symm).inv ≫ c.hom = d.hom ≫ q.inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, c.inv_hom_id, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image square factors at the functor level, before evaluation. -/
private theorem pullbackSquare_inv_comp {A B C D : Scheme.{u}}
    (j : B ⟶ A) (g : C ⟶ A) (i : D ⟶ C) (g' : D ⟶ B)
    (h_cart : IsPullback g' i j g) :
    (etaleAbelianSheafPullback_square j g i g' h_cart).inv ≫
        (etaleAbelianSheafPullback_comp g i).hom =
      (etaleAbelianSheafPullback_comp j g').hom ≫
        (eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) h_cart.w)).hom := by
  let c := etaleAbelianSheafPullback_comp g i
  let q := eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) h_cart.w.symm)
  let d := etaleAbelianSheafPullback_comp j g'
  change (c ≪≫ q ≪≫ d.symm).inv ≫ c.hom = _
  refine (iso_square_inv_comp c q d).trans ?_
  apply congrArg (fun t => d.hom ≫ t)
  exact congrArg Iso.hom
    (eqToIso_congrArg_symm (fun m : D ⟶ A => etaleAbelianSheafPullback m) h_cart.w)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
/-- Factor the specified coefficient isomorphism before evaluating sections. -/
private theorem openSquareSheafIso_factor {A B C D : Scheme.{u}}
    (j : B ⟶ A) (g : C ⟶ A) (i : D ⟶ C) (g' : D ⟶ B)
    [IsOpenImmersion j] [IsOpenImmersion i] (h_cart : IsPullback g' i j g)
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :
    ((etaleAbelianSheafPullback g').mapIso (etaleRestrictionSheafIsoPullback_app j F) ≪≫
        (etaleAbelianSheafPullback_square j g i g' h_cart).symm.app F ≪≫
        (etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)).symm).hom ≫
      (etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)).hom ≫
      ((etaleAbelianSheafPullback_comp g i).app F).hom =
    (etaleAbelianSheafPullback g').map (etaleRestrictionSheafIsoPullback_app j F).hom ≫
      ((etaleAbelianSheafPullback_comp j g').app F).hom ≫
      (eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) h_cart.w)).hom.app F := by
  let a := (etaleAbelianSheafPullback g').mapIso (etaleRestrictionSheafIsoPullback_app j F)
  let e := etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)
  let c := etaleAbelianSheafPullback_comp g i
  let sq := etaleAbelianSheafPullback_square j g i g' h_cart
  have h := congrArg (fun t => a.hom ≫ t.app F) (pullbackSquare_inv_comp j g i g' h_cart)
  change a.hom ≫ sq.inv.app F ≫ c.hom.app F =
    a.hom ≫ (etaleAbelianSheafPullback_comp j g').hom.app F ≫
      (eqToIso (congrArg (fun m => etaleAbelianSheafPullback m) h_cart.w)).hom.app F at h
  change (a.hom ≫ sq.inv.app F ≫ e.inv) ≫ e.hom ≫ c.hom.app F = _
  rw [Category.assoc, Category.assoc, e.inv_hom_id_assoc]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4000 in
/-- The canonical inverse-image square identifies section pullbacks on compatible
open charts. The scheme maps remain abstract throughout the adjunction calculation. -/
private theorem sectionPullback_open_square {A B C D : Scheme.{u}}
    (j : B ⟶ A) (g : C ⟶ A) (i : D ⟶ C) (g' : D ⟶ B)
    [IsOpenImmersion j] [IsOpenImmersion i]
    (h_cart : IsPullback g' i j g)
    (F : Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) (V : B.Etale) (W : D.Etale)
    (a : (etaleRestriction i).obj W ⟶ (smallEtalePullback g).obj ((etaleRestriction j).obj V))
    (b : W ⟶ (smallEtalePullback g').obj V)
    (h_chart : (etaleOpenImmersionSiteAdj i).unit.app W ≫ (smallEtalePullback i).map a ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) i g).inv.app
          ((etaleRestriction j).obj V) =
      b ≫ (smallEtalePullback g').map ((etaleOpenImmersionSiteAdj j).unit.app V) ≫
        (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g' j (i ≫ g)
          h_cart.w.symm).inv.app ((etaleRestriction j).obj V)) :
    abelianSheafSectionPullback g' ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V W b ≫
        ((etaleAbelianSheafPullback g').mapIso (etaleRestrictionSheafIsoPullback_app j F) ≪≫
          (etaleAbelianSheafPullback_square j g i g' h_cart).symm.app F ≪≫
          (etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)).symm).hom.hom.app
            (op W) =
      abelianSheafSectionPullback g F ((etaleRestriction j).obj V)
        ((etaleRestriction i).obj W) a := by
  let α := (etaleAbelianSheafPullback g').mapIso (etaleRestrictionSheafIsoPullback_app j F) ≪≫
    (etaleAbelianSheafPullback_square j g i g' h_cart).symm.app F ≪≫
    (etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)).symm
  let e := etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)
  let c := (etaleAbelianSheafPullback_comp g i).app F
  have he := openSquareSheafIso_factor j g i g' h_cart F
  have hec := congrArg (fun t => t.hom.app (op W)) he
  change α.hom.hom.app (op W) ≫
      e.hom.hom.app (op W) ≫ c.hom.hom.app (op W) =
    ((etaleAbelianSheafPullback g').map (etaleRestrictionSheafIsoPullback_app j F).hom).hom.app
        (op W) ≫
      ((etaleAbelianSheafPullback_comp j g').app F).hom.hom.app (op W) ≫
      ((eqToIso (congrArg (fun m => etaleAbelianSheafPullback m)
        h_cart.w)).hom.app F).hom.app
        (op W) at hec
  have hj := sectionPullback_comp j g' (i ≫ g)
    h_cart.w F
    ((etaleRestriction j).obj V) V W
    ((etaleOpenImmersionSiteAdj j).unit.app V)
    b
  have hi := sectionPullback_comp g i (i ≫ g) rfl F
    ((etaleRestriction j).obj V) ((etaleRestriction i).obj W) W
    a
    ((etaleOpenImmersionSiteAdj i).unit.app W)
  rw [← h_chart] at hj
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id] at hi
  have hh := hj.trans hi.symm
  apply (Iso.cancel_iso_hom_right _ _
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapIso e).app (op W))).mp
  apply (Iso.cancel_iso_hom_right _ _
    (((sheafToPresheaf _ AddCommGrpCat.{u}).mapIso c).app (op W))).mp
  change abelianSheafSectionPullback g'
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) V W b ≫
      α.hom.hom.app (op W) ≫ e.hom.hom.app (op W) ≫ c.hom.hom.app (op W) =
    abelianSheafSectionPullback g F ((etaleRestriction j).obj V)
      ((etaleRestriction i).obj W) a ≫ e.hom.hom.app (op W) ≫ c.hom.hom.app (op W)
  rw [hec, ← Category.assoc, sectionPullback_map]
  simp only [Category.assoc]
  change (etaleRestrictionSheafIsoPullback_app j F).hom.hom.app (op V) ≫
      abelianSheafSectionPullback g' (abelianPullbackAlong j F) V W
        b ≫
      ((etaleAbelianSheafPullback_comp j g').app F).hom.hom.app (op W) ≫
      ((eqToIso (congrArg (fun m => etaleAbelianSheafPullback m)
        h_cart.w)).hom.app F).hom.app
        (op W) =
    abelianSheafSectionPullback g F ((etaleRestriction j).obj V)
      ((etaleRestriction i).obj W) a ≫
      (etaleRestrictionSheafIsoPullback_app i (abelianPullbackAlong g F)).hom.hom.app
        (op W) ≫ c.hom.hom.app (op W)
  rw [restrictionIso_hom, restrictionIso_hom]
  exact hh


section OpenImmersion

variable {X' : Scheme.{u}} (j : X' ⟶ X) [IsOpenImmersion j]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the underlying open immersion from its triangle over the identity
object, without unfolding the implementation of the global chart map. -/
private theorem globalEtaleOpenImmersion_left {k : Type u} [Field k]
    {S S' : SchemeOverField k} (i : S' ⟶ S) [IsOpenImmersion i.left] :
    (globalEtaleOpenImmersion i).left = i.left := by
  have h := MorphismProperty.Over.w (globalEtaleOpenImmersion i)
  change (globalEtaleOpenImmersion i).left ≫ 𝟙 S.left =
    𝟙 S'.left ≫ i.left at h
  exact (Category.comp_id (globalEtaleOpenImmersion i).left).symm.trans
    (h.trans (Category.id_comp i.left))

/-- The base change of an open immersion to the chosen geometric fibres,
viewed as a morphism over the geometric point's field. -/
def geometricFiberOpenImmersion :
    geometricFiberOverField (j ≫ f) ybar ⟶ geometricFiberOverField f ybar :=
  Over.homMk
    (pullback.lift (pullback.fst ybar.hom (j ≫ f))
      (pullback.snd ybar.hom (j ≫ f) ≫ j)
      (by simp only [Category.assoc, pullback.condition]))
    (pullback.lift_fst _ _ _)

/-- The fibre map is cartesian over the given open immersion. -/
theorem isPullback_geometricFiberOpenImmersion :
    IsPullback (geometricFiberOpenImmersion f ybar j).left
      (pullback.snd ybar.hom (j ≫ f)) (pullback.snd ybar.hom f) j := by
  apply IsPullback.of_right _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback ybar.hom f)
  simpa only [geometricFiberOpenImmersion, Over.homMk_left, pullback.lift_fst] using
    IsPullback.of_hasPullback ybar.hom (j ≫ f)

instance isOpenImmersion_geometricFiberOpenImmersion :
    IsOpenImmersion (geometricFiberOpenImmersion f ybar j).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_geometricFiberOpenImmersion f ybar j).flip inferInstance

/-- The coefficient identification in the open-immersion square: restrict to
`X'`, then to its geometric fibre, or first restrict to `X_ȳ`, then to its
base-changed open. It is built from the canonical inverse-image adjunctions. -/
def geometricFiberOpenImmersionSheafIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    abelianPullbackAlong (pullback.snd ybar.hom (j ≫ f))
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) ≅
      (etaleRestrictionSheaf (geometricFiberOpenImmersion f ybar j).left
        AddCommGrpCat.{u}).obj
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) :=
  (Hom.etaleAbelianSheafPullback (pullback.snd ybar.hom (j ≫ f))).mapIso
      (etaleRestrictionSheafIsoPullback_app j F) ≪≫
    (etaleAbelianSheafPullback_square j (pullback.snd ybar.hom f)
      (geometricFiberOpenImmersion f ybar j).left (pullback.snd ybar.hom (j ≫ f))
      (isPullback_geometricFiberOpenImmersion f ybar j).flip).symm.app F ≪≫
    (etaleRestrictionSheafIsoPullback_app (geometricFiberOpenImmersion f ybar j).left
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)).symm

set_option backward.privateInPublic true in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric-fibre chart into the base change of the open neighbourhood,
viewed as an object of the original source site. -/
private def geometricFiberOpenIdentityToBaseChange {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (etaleRestriction (geometricFiberOpenImmersion f ybar j).left).obj
        (globalEtale (pullback ybar.hom (j ≫ f))) ⟶
      (smallEtalePullback (pullback.snd ybar.hom f)).obj
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U)) :=
  MorphismProperty.Over.homMk
    (pullback.lift (geometricFiberToBaseChange (j ≫ f) ybar x)
      (geometricFiberOpenImmersion f ybar j).left (by
        change geometricFiberToBaseChange (j ≫ f) ybar x ≫
            (pullback.snd U.hom (j ≫ f) ≫ j) =
          (geometricFiberOpenImmersion f ybar j).left ≫ pullback.snd ybar.hom f
        calc
          _ = pullback.snd ybar.hom (j ≫ f) ≫ j := by
            rw [← Category.assoc]
            exact congrArg (fun a => a ≫ j) (pullback.lift_snd _ _ _)
          _ = _ := (pullback.lift_snd _ _ _).symm))
    (by exact pullback.lift_snd _ _ _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem geometricFiberOpenIdentityToBaseChange_comp {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    geometricFiberOpenIdentityToBaseChange f ybar j x ≫
        (smallEtalePullback (pullback.snd ybar.hom f)).map
          ((openImmersionPullback j f).app U) =
      globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j) ≫
        geometricFiberIdentityToBaseChange f ybar x := by
  apply (MorphismProperty.Over.forget @Etale ⊤ (pullback ybar.hom f) ⋙
    Over.forget (pullback ybar.hom f)).map_injective
  change (geometricFiberOpenIdentityToBaseChange f ybar j x).left ≫
      ((smallEtalePullback (pullback.snd ybar.hom f)).map
        ((openImmersionPullback j f).app U)).left =
    (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j)).left ≫
      (geometricFiberIdentityToBaseChange f ybar x).left
  rw [globalEtaleOpenImmersion_left]
  apply pullback.hom_ext
  · apply pullback.hom_ext <;>
      simp [geometricFiberOpenIdentityToBaseChange,
        geometricFiberIdentityToBaseChange, geometricFiberToBaseChange,
        geometricFiberOpenImmersion,
        openImmersionPullback, MorphismProperty.Over.pullback_map_left, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
  · simp [geometricFiberOpenIdentityToBaseChange,
      geometricFiberIdentityToBaseChange,
      MorphismProperty.Over.pullback_map_left, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two iterated pullback charts have the same two projections. -/
private theorem geometricFiberOpenIdentityToBaseChange_compare {U : Y.Etale}
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    (etaleOpenImmersionSiteAdj (geometricFiberOpenImmersion f ybar j).left).unit.app
        (globalEtale (pullback ybar.hom (j ≫ f))) ≫
      (smallEtalePullback (geometricFiberOpenImmersion f ybar j).left).map
        (geometricFiberOpenIdentityToBaseChange f ybar j x) ≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (geometricFiberOpenImmersion f ybar j).left (pullback.snd ybar.hom f)).inv.app
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U)) =
    geometricFiberIdentityToBaseChange (j ≫ f) ybar x ≫
      (smallEtalePullback (pullback.snd ybar.hom (j ≫ f))).map
        ((etaleOpenImmersionSiteAdj j).unit.app ((smallEtalePullback (j ≫ f)).obj U)) ≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (pullback.snd ybar.hom (j ≫ f)) j
        ((geometricFiberOpenImmersion f ybar j).left ≫ pullback.snd ybar.hom f)
        (isPullback_geometricFiberOpenImmersion f ybar j).flip.w.symm).inv.app
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U)) := by
  apply (MorphismProperty.Over.forget @Etale ⊤ (pullback ybar.hom (j ≫ f)) ⋙
    Over.forget (pullback ybar.hom (j ≫ f))).map_injective
  change ((etaleOpenImmersionSiteAdj (geometricFiberOpenImmersion f ybar j).left).unit.app
        (globalEtale (pullback ybar.hom (j ≫ f)))).left ≫
      ((smallEtalePullback (geometricFiberOpenImmersion f ybar j).left).map
        (geometricFiberOpenIdentityToBaseChange f ybar j x)).left ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (geometricFiberOpenImmersion f ybar j).left (pullback.snd ybar.hom f)).inv.app
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U))).left =
    (geometricFiberIdentityToBaseChange (j ≫ f) ybar x).left ≫
      ((smallEtalePullback (pullback.snd ybar.hom (j ≫ f))).map
        ((etaleOpenImmersionSiteAdj j).unit.app ((smallEtalePullback (j ≫ f)).obj U))).left ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
        (pullback.snd ybar.hom (j ≫ f)) j
        ((geometricFiberOpenImmersion f ybar j).left ≫ pullback.snd ybar.hom f)
        (isPullback_geometricFiberOpenImmersion f ybar j).flip.w.symm).inv.app
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U))).left
  apply pullback.hom_ext <;>
    simp [geometricFiberOpenIdentityToBaseChange, geometricFiberIdentityToBaseChange,
      geometricFiberToBaseChange, geometricFiberOpenImmersion,
      etaleOpenImmersionSiteAdj, MorphismProperty.Over.pullback_map_left,
      MorphismProperty.Over.pullbackComp, Category.assoc]

/-- Expose the specified coefficient comparison without normalising its chosen
inverse-image functors while applying the open-square calculation. -/
private theorem geometricFiberOpenImmersionSheafIso_eq
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    geometricFiberOpenImmersionSheafIso f ybar j F =
      (etaleAbelianSheafPullback (pullback.snd ybar.hom (j ≫ f))).mapIso
        (etaleRestrictionSheafIsoPullback_app j F) ≪≫
      (etaleAbelianSheafPullback_square j (pullback.snd ybar.hom f)
        (geometricFiberOpenImmersion f ybar j).left (pullback.snd ybar.hom (j ≫ f))
        (isPullback_geometricFiberOpenImmersion f ybar j).flip).symm.app F ≪≫
      (etaleRestrictionSheafIsoPullback_app (geometricFiberOpenImmersion f ybar j).left
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)).symm := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual open chart pullback is transported by the specified coefficient
isomorphism, not by an independently chosen identification. -/
private theorem geometricFiberOpenImmersionSheafIso_section
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U) :
    etaleAbelianPushforwardSectionToGeometricFiberSections (j ≫ f) ybar
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U x ≫
        (geometricFiberOpenImmersionSheafIso f ybar j F).hom.hom.app
          (op (globalEtale (pullback ybar.hom (j ≫ f)))) =
      abelianSheafSectionPullback (pullback.snd ybar.hom f) F
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U))
        ((etaleRestriction (geometricFiberOpenImmersion f ybar j).left).obj
          (globalEtale (pullback ybar.hom (j ≫ f))))
        (geometricFiberOpenIdentityToBaseChange f ybar j x) := by
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback,
    geometricFiberOpenImmersionSheafIso_eq]
  exact sectionPullback_open_square j (pullback.snd ybar.hom f)
    (geometricFiberOpenImmersion f ybar j).left (pullback.snd ybar.hom (j ≫ f))
    (isPullback_geometricFiberOpenImmersion f ybar j).flip F
    ((smallEtalePullback (j ≫ f)).obj U) (globalEtale (pullback ybar.hom (j ≫ f)))
    (geometricFiberOpenIdentityToBaseChange f ybar j x)
    (geometricFiberIdentityToBaseChange (j ≫ f) ybar x)
    (geometricFiberOpenIdentityToBaseChange_compare f ybar j x)

set_option backward.privateInPublic true in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the fibre open of the pullback of an extended section is the
actual section pullback of the original section on the open neighbourhood. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_restrict
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U)
    (σ : compactSupportSections (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U) :
    (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.map
        (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j)).op
        (etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x
          (compactSupportSectionsOpenImmersion j f F U σ).val) =
      abelianSheafSectionPullback (pullback.snd ybar.hom f) F
        ((etaleRestriction j).obj ((smallEtalePullback (j ≫ f)).obj U))
        ((etaleRestriction (geometricFiberOpenImmersion f ybar j).left).obj
          (globalEtale (pullback ybar.hom (j ≫ f))))
        (geometricFiberOpenIdentityToBaseChange f ybar j x) σ.val := by
  have hn := ConcreteCategory.congr_hom
    (abelianSheafSectionPullback_naturality (pullback.snd ybar.hom f) F
      ((openImmersionPullback j f).app U) _
      (geometricFiberOpenIdentityToBaseChange f ybar j x))
      (compactSupportSectionsOpenImmersion j f F U σ).val
  rw [geometricFiberOpenIdentityToBaseChange_comp] at hn
  have hr := compactSupportSectionsOpenImmersion_restrict j f F U σ
  change F.obj.map ((openImmersionPullback j f).app U).op
    (compactSupportSectionsOpenImmersion j f F U σ).val = σ.val at hr
  change abelianSheafSectionPullback _ _ _ _ _
      (F.obj.map ((openImmersionPullback j f).app U).op
        (compactSupportSectionsOpenImmersion j f F U σ).val) = _ at hn
  rw [hr] at hn
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback]
  convert hn.symm using 1 <;>
    simp only [abelianSheafSectionPullback, op_comp, Functor.map_comp,
      AddCommGrpCat.comp_apply, abelianPullbackAlong, Functor.comp_obj,
      geometricFiberOverField, Over.left] <;> rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the geometric-fibre pullback of an extended section is the
original fibre section transported by the canonical coefficient comparison. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_restrict_iso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U)
    (σ : compactSupportSections (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U) :
    (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.map
        (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j)).op
        (etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x
          (compactSupportSectionsOpenImmersion j f F U σ).val) =
      (geometricFiberOpenImmersionSheafIso f ybar j F).hom.hom.app
        (op (globalEtale (pullback ybar.hom (j ≫ f))))
        (etaleAbelianPushforwardSectionToGeometricFiberSections (j ≫ f) ybar
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U x σ.val) := by
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_restrict]
  have he := ConcreteCategory.congr_hom
    (geometricFiberOpenImmersionSheafIso_section f ybar j F U x) σ.val
  simp only [AddCommGrpCat.comp_apply] at he
  exact he.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The left path of the open-immersion square on a neighbourhood representative
is the geometric-fibre pullback of its actual extension. -/
theorem etaleLowerShriekStalkToCompactSupport_openImmersion_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U)
    (σ : compactSupportSections (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U) :
    (etaleLowerShriekStalkToCompactSupport f ybar F
      ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekOpenImmersion j f).app F))
        ((toSmallEtalePoint ybar).toPresheafFiber U x
          ((etaleLowerShriek (j ≫ f)).obj
            ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj σ))).val =
      etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x
        (compactSupportSectionsOpenImmersion j f F U σ).val := by
  have hn := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_naturality
      ((etaleLowerShriekOpenImmersion j f).app F).hom U x) σ
  simp only [AddCommGrpCat.comp_apply] at hn
  change (etaleLowerShriekStalkToCompactSupport f ybar F
    ((toSmallEtalePoint ybar).presheafFiber.map
      ((etaleLowerShriekOpenImmersion j f).app F).hom
      ((toSmallEtalePoint ybar).toPresheafFiber U x
        ((etaleRestrictionSheaf j AddCommGrpCat.{u} ⋙ etaleLowerShriek (j ≫ f)).obj F).obj
        σ))).val = _
  rw [hn, etaleLowerShriekOpenImmersion_app_apply,
    etaleLowerShriekStalkToCompactSupport_apply]

/-- The base-changed open image consists of points mapping into the original
open image. -/
theorem geometricFiberOpenImmersion_range :
    Set.range (geometricFiberOpenImmersion f ybar j).left =
      (pullback.snd ybar.hom f) ⁻¹' Set.range j := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback
      (isPullback_geometricFiberOpenImmersion f ybar j).flip Set.univ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a neighbourhood extension is supported in the base-changed
open image. This uses the support inclusion for the actual section pullback. -/
theorem etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_mem_image
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj U)
    (σ : compactSupportSections (j ≫ f)
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) U) :
    etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U x
        (compactSupportSectionsOpenImmersion j f F U σ).val ∈
      abelianSheafSectionsSupportedIn
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f))
        (Set.range (geometricFiberOpenImmersion f ybar j).left) := by
  apply (mem_abelianSheafSectionsSupportedIn_iff _ _ _ _).mpr
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_eq_pullback]
  intro z hz
  have hs := abelianSheafSectionSupport_pullback_subset (pullback.snd ybar.hom f)
    F ((smallEtalePullback f).obj U) (globalEtale (pullback ybar.hom f))
    (geometricFiberIdentityToBaseChange f ybar x)
    (compactSupportSectionsOpenImmersion j f F U σ).val hz
  change ((geometricFiberIdentityToBaseChange f ybar x).left ≫
      pullback.fst ((smallEtalePullback f).obj U).hom
        (pullback.snd ybar.hom f)) z ∈
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj U)
      (compactSupportSectionsOpenImmersion j f F U σ).val :
        Set ((smallEtalePullback f).obj U).left) at hs
  have ha : (geometricFiberIdentityToBaseChange f ybar x).left ≫
      pullback.fst ((smallEtalePullback f).obj U).hom (pullback.snd ybar.hom f) =
      geometricFiberToBaseChange f ybar x := pullback.lift_fst _ _ _
  rw [ha] at hs
  rw [compactSupportSectionsOpenImmersion_support] at hs
  obtain ⟨w, hw, he⟩ := hs
  rw [geometricFiberOpenImmersion_range]
  refine ⟨(pullback.snd U.hom (j ≫ f)) w, ?_⟩
  have he' := congrArg (fun t => (pullback.snd U.hom f) t) he
  have h₁ : ((openImmersionPullback j f).app U).left ≫ pullback.snd U.hom f =
      pullback.snd U.hom (j ≫ f) ≫ j := by
    simp [openImmersionPullback]
  have h₂ : geometricFiberToBaseChange f ybar x ≫ pullback.snd U.hom f =
      pullback.snd ybar.hom f := pullback.lift_snd _ _ _
  have h₃ := congrArg (fun a => a w) h₁
  have h₄ := congrArg (fun a => a z) h₂
  exact h₃.symm.trans (he'.trans h₄)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every source-stalk element follows the left path to a section supported in
the geometric-fibre open image. -/
theorem etaleLowerShriekStalkToCompactSupport_openImmersion_mem_image
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
      ((etaleLowerShriek (j ≫ f)).obj
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F))) :
    (etaleLowerShriekStalkToCompactSupport f ybar F
      ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekOpenImmersion j f).app F)) σ)).val ∈
      abelianSheafSectionsSupportedIn
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f))
        (Set.range (geometricFiberOpenImmersion f ybar j).left) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  obtain ⟨U, x, τ, rfl⟩ := (toSmallEtalePoint ybar).toPresheafFiber_jointly_surjective
    (P := ((etaleLowerShriek (j ≫ f)).obj
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj) σ
  rw [etaleLowerShriekStalkToCompactSupport_openImmersion_apply]
  exact etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_mem_image
    f ybar j F U x τ

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The square in the proof of Stacks 0F76 commutes for an open immersion of
sources. Both vertical maps are the existing covariance maps given by extension
of properly supported sections; the coefficient transport is canonical. -/
theorem etaleLowerShriekStalkToCompactSupport_openImmersion
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekOpenImmersion j f).app F) ≫
        etaleLowerShriekStalkToCompactSupport f ybar F =
      etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) ≫
        AddCommGrpCat.ofHom
          (globalSectionsCompactSupportMapIso (geometricFiberOverField (j ≫ f) ybar)
            (geometricFiberOpenImmersionSheafIso f ybar j F)) ≫
        AddCommGrpCat.ofHom
          (globalSectionsCompactSupportOpenImmersion (geometricFiberOpenImmersion f ybar j)
            (abelianPullbackAlong (pullback.snd ybar.hom f) F)) := by
  letI : LocallySmall.{u} Y.Etale := locallySmall_self _
  apply AddCommGrpCat.ext
  intro σ
  obtain ⟨U, x, τ, rfl⟩ := (toSmallEtalePoint ybar).toPresheafFiber_jointly_surjective
    (P := ((etaleLowerShriek (j ≫ f)).obj
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj) σ
  apply Subtype.ext
  change (etaleLowerShriekStalkToCompactSupport f ybar F
      ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekOpenImmersion j f).app F))
        ((toSmallEtalePoint ybar).toPresheafFiber U x
          ((etaleLowerShriek (j ≫ f)).obj
            ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj τ))).val =
    (globalSectionsCompactSupportOpenImmersion (geometricFiberOpenImmersion f ybar j)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (globalSectionsCompactSupportMapIso (geometricFiberOverField (j ≫ f) ybar)
        (geometricFiberOpenImmersionSheafIso f ybar j F)
        (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)
          ((toSmallEtalePoint ybar).toPresheafFiber U x
            ((etaleLowerShriek (j ≫ f)).obj
              ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj τ)))).val
  let η := globalSectionsCompactSupportMapIso (geometricFiberOverField (j ≫ f) ybar)
    (geometricFiberOpenImmersionSheafIso f ybar j F)
    (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)
      ((toSmallEtalePoint ybar).toPresheafFiber U x
        ((etaleLowerShriek (j ≫ f)).obj
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj τ))
  rw [etaleLowerShriekStalkToCompactSupport_openImmersion_apply]
  letI : IsOpenImmersion
      (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j)).left := by
    rw [globalEtaleOpenImmersion_left]
    infer_instance
  apply supportedSection_ext_of_isOpenImmersion
    (abelianPullbackAlong (pullback.snd ybar.hom f) F)
    (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j))
    _ _ (by
      rw [globalEtaleOpenImmersion_left]
      exact etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_mem_image
        f ybar j F U x τ)
    (by
      rw [globalEtaleOpenImmersion_left]
      exact globalSectionsCompactSupportOpenImmersion_mem_image
        (geometricFiberOpenImmersion f ybar j)
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) η)
  rw [etaleAbelianPushforwardSectionToGeometricFiberSections_openImmersion_restrict_iso]
  change _ = (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj.map
    (globalEtaleOpenImmersion (geometricFiberOpenImmersion f ybar j)).op
    (extendGlobalCompactSupportSection (geometricFiberOpenImmersion f ybar j)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F) η)
  refine Eq.trans ?_ (globalSectionsCompactSupportOpenImmersion_restrict
    (geometricFiberOpenImmersion f ybar j)
    (abelianPullbackAlong (pullback.snd ybar.hom f) F) η).symm
  change _ = η.val
  dsimp only [η]
  rw [globalSectionsCompactSupportMapIso_apply,
    etaleLowerShriekStalkToCompactSupport_apply]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Injectivity on an open source suffices to compare any two stalk elements
lifted from that open. No quasi-compactness of the ambient source is needed. -/
theorem etaleLowerShriekStalkToCompactSupport_openImmersion_injective_on_image
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : Function.Injective (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)))
    (a b : ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
      ((etaleLowerShriek (j ≫ f)).obj
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)))
    (hab : etaleLowerShriekStalkToCompactSupport f ybar F
        ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekOpenImmersion j f).app F)) a) =
      etaleLowerShriekStalkToCompactSupport f ybar F
        ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekOpenImmersion j f).app F)) b)) : a = b := by
  have he := ConcreteCategory.congr_hom
    (etaleLowerShriekStalkToCompactSupport_openImmersion f ybar j F)
  have hab' := (he a).symm.trans (hab.trans (he b))
  have ht := globalSectionsCompactSupportOpenImmersion_injective
    (geometricFiberOpenImmersion f ybar j)
    (abelianPullbackAlong (pullback.snd ybar.hom f) F) hab'
  apply h
  apply Subtype.ext
  have hv := congrArg Subtype.val ht
  let e := geometricFiberOpenImmersionSheafIso f ybar j F
  change e.hom.hom.app (op (globalEtale (pullback ybar.hom (j ≫ f))))
      (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) a).val =
    e.hom.hom.app (op (globalEtale (pullback ybar.hom (j ≫ f))))
      (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) b).val at hv
  have hi := congrArg (fun t => e.inv.hom.app
    (op (globalEtale (pullback ybar.hom (j ≫ f)))) t) hv
  have hl (z : (abelianPullbackAlong (pullback.snd ybar.hom (j ≫ f))
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)).obj.obj
      (op (globalEtale (pullback ybar.hom (j ≫ f))))) :
      e.inv.hom.app (op (globalEtale (pullback ybar.hom (j ≫ f))))
        (e.hom.hom.app (op (globalEtale (pullback ybar.hom (j ≫ f)))) z) = z :=
    ConcreteCategory.congr_hom
      (congrArg (fun a :
          abelianPullbackAlong (pullback.snd ybar.hom (j ≫ f))
              ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) ⟶
            abelianPullbackAlong (pullback.snd ybar.hom (j ≫ f))
              ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) => a.hom.app
        (op (globalEtale (pullback ybar.hom (j ≫ f))))) e.hom_inv_id) z
  exact (hl _).symm.trans (hi.trans (hl _))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Surjectivity on an open source supplies preimages for sections in the
image of its compact-support covariance map. -/
theorem etaleLowerShriekStalkToCompactSupport_openImmersion_surjective_on_image
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : Function.Surjective (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
      ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F)))
    (t : globalSectionsCompactSupportSubgroup (geometricFiberOverField (j ≫ f) ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom (j ≫ f))
        ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F))) :
    ∃ s, etaleLowerShriekStalkToCompactSupport f ybar F s =
      globalSectionsCompactSupportOpenImmersion (geometricFiberOpenImmersion f ybar j)
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalSectionsCompactSupportMapIso (geometricFiberOverField (j ≫ f) ybar)
          (geometricFiberOpenImmersionSheafIso f ybar j F) t) := by
  obtain ⟨a, ha⟩ := h t
  refine ⟨(((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
    ((etaleLowerShriekOpenImmersion j f).app F)) a, ?_⟩
  have he := ConcreteCategory.congr_hom
    (etaleLowerShriekStalkToCompactSupport_openImmersion f ybar j F) a
  change etaleLowerShriekStalkToCompactSupport f ybar F
      ((((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekOpenImmersion j f).app F)) a) =
    globalSectionsCompactSupportOpenImmersion (geometricFiberOpenImmersion f ybar j)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (globalSectionsCompactSupportMapIso (geometricFiberOverField (j ≫ f) ybar)
        (geometricFiberOpenImmersionSheafIso f ybar j F)
        (etaleLowerShriekStalkToCompactSupport (j ≫ f) ybar
          ((etaleRestrictionSheaf j AddCommGrpCat.{u}).obj F) a)) at he
  rw [ha] at he
  exact he

end OpenImmersion

section CompactificationSquare

variable {Xbar : Scheme.{u}} (j : X ⟶ Xbar) (fbar : Xbar ⟶ Y)
    [IsOpenImmersion j] [IsProper fbar]
    [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (etaleRestriction j).op.HasLeftKanExtension F]
    [HasWeakSheafify Xbar.smallEtaleTopology AddCommGrpCat.{u}]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- On a germ, inverse compactification is the existing explicit restriction
of sections, rather than an independently chosen inverse stalk map. -/
theorem etaleLowerShriekCompactify_stalk_inverse_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (x : (toSmallEtalePoint ybar).fiber.obj V)
    (σ : compactSupportSections fbar ((abelianExtensionByZero j).obj F) V) :
    (((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
      ((etaleLowerShriekCompactifyIso j fbar).inv.app F))
        ((toSmallEtalePoint ybar).toPresheafFiber V x
          ((etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F)).obj σ) =
    (toSmallEtalePoint ybar).toPresheafFiber V x
      ((etaleLowerShriek (j ≫ fbar)).obj F).obj
      (etaleLowerShriekCompactifyInverse j fbar F V σ) := by
  let α : (etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F) ⟶
      (etaleLowerShriek (j ≫ fbar)).obj F :=
    (etaleLowerShriekCompactifyIso j fbar).inv.app F
  have hn := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_naturality
      (P := ((etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F)).obj)
      (Q := ((etaleLowerShriek (j ≫ fbar)).obj F).obj) α.hom V x) σ
  change ((toSmallEtalePoint ybar).presheafFiber.map α.hom)
      ((toSmallEtalePoint ybar).toPresheafFiber V x
        ((etaleLowerShriek fbar).obj ((abelianExtensionByZero j).obj F)).obj σ) = _
  simp only [AddCommGrpCat.comp_apply] at hn
  have hr : α.hom.app (op V) σ = etaleLowerShriekCompactifyInverse j fbar F V σ :=
    etaleLowerShriekCompactifyIso_inv_app_apply j fbar F V σ
  exact hn.trans (congrArg (fun τ : compactSupportSections (j ≫ fbar) F V =>
    (toSmallEtalePoint ybar).toPresheafFiber V x
      ((etaleLowerShriek (j ≫ fbar)).obj F).obj τ) hr)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Compactification commutes with the specified forward stalk comparison.
The fibre transport is the pullback of the actual extension-by-zero unit,
followed by the canonical open-square coefficient identification and covariance.
The compactification is supplied explicitly. -/
theorem etaleLowerShriekStalkToCompactSupport_compactify
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
        ((etaleLowerShriekCompactify j fbar).app F) ≫
      etaleLowerShriekStalkToCompactSupport fbar ybar
        ((abelianExtensionByZero j).obj F) =
    etaleLowerShriekStalkToCompactSupport (j ≫ fbar) ybar F ≫
      AddCommGrpCat.ofHom (globalSectionsCompactSupportMapIso
        (geometricFiberOverField (j ≫ fbar) ybar)
        ((etaleAbelianSheafPullback (pullback.snd ybar.hom (j ≫ fbar))).mapIso
          (@asIso _ _ _ _ ((abelianExtensionByZero_adjunction j).unit.app F)
            (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j F)))) ≫
      AddCommGrpCat.ofHom (globalSectionsCompactSupportMapIso
        (geometricFiberOverField (j ≫ fbar) ybar)
        (geometricFiberOpenImmersionSheafIso fbar ybar j
          ((abelianExtensionByZero j).obj F))) ≫
      AddCommGrpCat.ofHom (globalSectionsCompactSupportOpenImmersion
        (geometricFiberOpenImmersion fbar ybar j)
        (abelianPullbackAlong (pullback.snd ybar.hom fbar)
          ((abelianExtensionByZero j).obj F))) := by
  change ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
    (((etaleLowerShriek (j ≫ fbar)).map
      ((abelianExtensionByZero_adjunction j).unit.app F)) ≫
      ((etaleLowerShriekOpenImmersion j fbar).app
        ((abelianExtensionByZero j).obj F))) ≫ _ = _
  rw [Functor.map_comp, Category.assoc,
    etaleLowerShriekStalkToCompactSupport_openImmersion,
    ← Category.assoc, ← Category.assoc]
  have hu := etaleLowerShriekStalkToCompactSupport_mapIso (j ≫ fbar) ybar
    (@asIso _ _ _ _ ((abelianExtensionByZero_adjunction j).unit.app F)
      (abelianExtensionByZero_unit_isIso_of_isOpenImmersion j F))
  simp only [Functor.comp_obj, Functor.id_obj, asIso_hom] at hu
  rw [hu]
  simp only [Category.assoc]

end CompactificationSquare


/-- Injectivity descends through a commutative square with injective left
transport. -/
private theorem stalkTargetOpenSquare_injective
    {A B C D : AddCommGrpCat.{u}} (l : A ⟶ B) (c : A ⟶ C)
    (d : B ⟶ D) (r : C ⟶ D) (sq : l ≫ d = c ≫ r)
    (hl : Function.Injective l) (hd : Function.Injective d) :
    Function.Injective c := by
  intro a b hab
  apply hl
  apply hd
  have ha := ConcreteCategory.congr_hom sq a
  have hb := ConcreteCategory.congr_hom sq b
  change d (l a) = r (c a) at ha
  change d (l b) = r (c b) at hb
  exact ha.trans ((congrArg r hab).trans hb.symm)

/-- Surjectivity descends through a commutative square with surjective left
transport and injective right transport. -/
private theorem stalkTargetOpenSquare_surjective
    {A B C D : AddCommGrpCat.{u}} (l : A ⟶ B) (c : A ⟶ C)
    (d : B ⟶ D) (r : C ⟶ D) (sq : l ≫ d = c ≫ r)
    (hl : Function.Surjective l) (hr : Function.Injective r)
    (hd : Function.Surjective d) : Function.Surjective c := by
  intro t
  obtain ⟨b, hb⟩ := hd (r t)
  obtain ⟨a, ha⟩ := hl b
  refine ⟨a, hr ?_⟩
  have he := ConcreteCategory.congr_hom sq a
  change d (l a) = r (c a) at he
  rw [ha, hb] at he
  exact he.symm

section TargetOpenReduction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {Y' : Scheme.{u}} (i : Y' ⟶ Y) [IsOpenImmersion i]
    (ybar' : GeometricPoint Y')

/-- The specified neighbourhood transport: pull back the stalk and apply the
actual lower-shriek base-change mate on the cartesian pullback of `f`. -/
def etaleLowerShriekStalkTargetOpenMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (pullbackSheafFiberIso i ybar' ((etaleLowerShriek f).obj F)).hom ≫
    ((toSmallEtalePoint ybar').sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
      ((etaleLowerShriekBaseChange f i (pullback.fst i f) (pullback.snd i f)
        (IsPullback.of_hasPullback i f).flip).app F)

/-- Zariski neighbourhood restriction commutes with the specified forward
comparison, using the actual pullback coefficients and geometric-fibre map.
The original point is `ybar'.map i`, so the lift of the point is explicit. -/
theorem etaleLowerShriekStalkToCompactSupport_targetOpen
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleLowerShriekStalkTargetOpenMap f i ybar' F ≫
      etaleLowerShriekStalkToCompactSupport (pullback.fst i f) ybar'
        ((etaleAbelianSheafPullback (pullback.snd i f)).obj F) =
    etaleLowerShriekStalkToCompactSupport f (ybar'.map i) F ≫
      AddCommGrpCat.ofHom (geometricFiberBaseChangeCompactSupportMap f i
        (pullback.fst i f) (pullback.snd i f)
        (IsPullback.of_hasPullback i f).flip ybar' F) := by
  sorry

/-- The neighbourhood transport is invertible: both the stalk pullback
comparison and the specified lower-shriek base-change mate are invertible. -/
theorem etaleLowerShriekStalkTargetOpenMap_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (etaleLowerShriekStalkTargetOpenMap f i ybar' F) := by
  unfold etaleLowerShriekStalkTargetOpenMap
  infer_instance

/-- The specified geometric-fibre comparison identifies compactly supported
sections, since it is an isomorphism over the unchanged geometric-point field.
This statement concerns the actual section pullback, not a chosen bijection. -/
theorem etaleLowerShriekStalkTargetOpen_fiber_bijective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Bijective (geometricFiberBaseChangeCompactSupportMap f i
      (pullback.fst i f) (pullback.snd i f)
      (IsPullback.of_hasPullback i f).flip ybar' F) := by
  sorry

/-- Injectivity can be checked after restricting the target to an open
neighbourhood of the point; in particular the neighbourhood may be affine. -/
theorem etaleLowerShriekStalkToCompactSupport_injective_of_targetOpen
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : Function.Injective
      (etaleLowerShriekStalkToCompactSupport (pullback.fst i f) ybar'
        ((etaleAbelianSheafPullback (pullback.snd i f)).obj F))) :
    Function.Injective (etaleLowerShriekStalkToCompactSupport f (ybar'.map i) F) := by
  letI := etaleLowerShriekStalkTargetOpenMap_isIso f i ybar' F
  exact stalkTargetOpenSquare_injective _ _ _ _
    (etaleLowerShriekStalkToCompactSupport_targetOpen f i ybar' F)
    (ConcreteCategory.bijective_of_isIso
      (etaleLowerShriekStalkTargetOpenMap f i ybar' F)).1 h

/-- Surjectivity can be checked on the actual base change to an open
neighbourhood, with the pulled-back sheaf as coefficient. -/
theorem etaleLowerShriekStalkToCompactSupport_surjective_of_targetOpen
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : Function.Surjective
      (etaleLowerShriekStalkToCompactSupport (pullback.fst i f) ybar'
        ((etaleAbelianSheafPullback (pullback.snd i f)).obj F))) :
    Function.Surjective (etaleLowerShriekStalkToCompactSupport f (ybar'.map i) F) := by
  letI := etaleLowerShriekStalkTargetOpenMap_isIso f i ybar' F
  exact stalkTargetOpenSquare_surjective _ _ _ _
    (etaleLowerShriekStalkToCompactSupport_targetOpen f i ybar' F)
    (ConcreteCategory.bijective_of_isIso
      (etaleLowerShriekStalkTargetOpenMap f i ybar' F)).2
    (etaleLowerShriekStalkTargetOpen_fiber_bijective f i ybar' F).1 h

end TargetOpenReduction

/-- Inverse coefficient transport cancels on compactly supported sections. -/
private theorem stalkCompactSupportMapIso_symm_apply
    {k : Type u} [Field k]
    (S : SchemeOverField k) [IsSeparated S.hom] [LocallyOfFiniteType S.hom]
    {F G : Sheaf S.left.smallEtaleTopology AddCommGrpCat.{u}} (e : F ≅ G)
    (σ : globalSectionsCompactSupportSubgroup S G) :
    globalSectionsCompactSupportMapIso S e
      (globalSectionsCompactSupportMapIso S e.symm σ) = σ := by
  apply Subtype.ext
  simp only [globalSectionsCompactSupportMapIso_apply, Iso.symm_hom]
  exact ConcreteCategory.congr_hom
    (congrArg (fun α : G ⟶ G => α.hom.app (op (globalEtale S.left)))
      e.inv_hom_id) σ.val

section QuasiCompactSourceReduction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The support of an actual properly supported section over an affine
neighbourhood lies over a quasi-compact open of the original source. -/
theorem etaleLowerShriekStalk_affineRepresentative_support
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : Y.Etale) [IsAffine U.left] (σ : compactSupportSections f F U) :
    ∃ W : X.Opens, IsCompact (W : Set X) ∧
      (abelianSheafSectionSupport F ((smallEtalePullback f).obj U) σ.val :
        Set ((smallEtalePullback f).obj U).left) ⊆
          (pullback.snd U.hom f) ⁻¹' (W : Set X) := by
  letI : CompactSpace U.left := inferInstance
  letI : CompactSpace ((𝟭 Scheme).obj U.left) := by
    change CompactSpace U.left
    infer_instance
  let Z := abelianSheafSectionSupport F ((smallEtalePullback f).obj U) σ.val
  letI : ClosedSubset.IsProperOver (pullback.fst U.hom f) Z := σ.property
  have hZ : IsCompact (Z : Set ((smallEtalePullback f).obj U).left) :=
    properSupport_isCompact (pullback.fst U.hom f) Z
  obtain ⟨W, hW, hZW⟩ := compactSubset_exists_quasiCompactOpen
    ((pullback.snd U.hom f) '' (Z : Set ((smallEtalePullback f).obj U).left))
    (hZ.image (pullback.snd U.hom f).continuous)
  exact ⟨W, hW, fun z hz => hZW (Set.mem_image_of_mem _ hz)⟩

/-- A finite family admits affine neighbourhood representatives supported over
one quasi-compact open of the ORIGINAL source. The last equality records the
actual covariance lift of each stalk element. No open is selected as data. -/
theorem etaleLowerShriekStalk_quasiCompactSource_representative
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (a : Fin n → ((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).obj
      ((etaleLowerShriek f).obj F)) :
    ∃ W : X.Opens, IsCompact (W : Set X) ∧ ∀ k,
      ∃ (U : Y.Etale) (x : (toSmallEtalePoint ybar).fiber.obj U)
        (σ : compactSupportSections f F U)
        (τ : compactSupportSections (W.ι ≫ f)
          ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F) U),
        IsAffine U.left ∧
        (abelianSheafSectionSupport F ((smallEtalePullback f).obj U) σ.val :
          Set ((smallEtalePullback f).obj U).left) ⊆
            (pullback.snd U.hom f) ⁻¹' (W : Set X) ∧
        compactSupportSectionsOpenImmersion W.ι f F U τ = σ ∧
        (((toSmallEtalePoint ybar).sheafFiber : _ ⥤ AddCommGrpCat.{u}).map
          ((etaleLowerShriekOpenImmersion W.ι f).app F))
          ((toSmallEtalePoint ybar).toPresheafFiber U x
            ((etaleLowerShriek (W.ι ≫ f)).obj
              ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F)).obj τ) = a k := by
  classical
  let p := toSmallEtalePoint ybar
  let H := (etaleLowerShriek f).obj F
  have haff : ∀ k, ∃ (U : Y.Etale) (x : p.fiber.obj U)
      (σ : compactSupportSections f F U), IsAffine U.left ∧
      (p.toPresheafFiber U x H.obj) σ = a k := by
    intro k
    obtain ⟨U, x, σ, hσ⟩ := p.toPresheafFiber_jointly_surjective (P := H.obj) (a k)
    let q : Spec (.of ybar.K) ⟶ U.left := x.left
    obtain ⟨R, j, hj, hxj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := q default) (U := ⊤) (by trivial)
    letI : IsOpenImmersion j := hj
    have hxrange : Set.range q ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      simpa only [show z = default from Subsingleton.elim _ _] using hxj
    let l := IsOpenImmersion.lift j q hxrange
    have hl : l ≫ j = q := IsOpenImmersion.lift_fac j q hxrange
    let V : Y.Etale := Etale.mk (j ≫ U.hom)
    let v : p.fiber.obj V := Over.homMk l (by
      change l ≫ (j ≫ U.hom) = ybar.hom
      rw [← Category.assoc, hl]
      exact Over.w x)
    let g : V ⟶ U := MorphismProperty.Over.homMk j rfl (by trivial)
    have hv : p.fiber.map g v = x := by
      apply Over.OverMorphism.ext
      exact hl
    let τ := H.obj.map g.op σ
    have hV : IsAffine V.left := by
      change IsAffine (Spec R)
      infer_instance
    refine ⟨V, v, τ, hV, ?_⟩
    have hw := ConcreteCategory.congr_hom (p.toPresheafFiber_w g v H.obj) σ
    simp only [AddCommGrpCat.comp_apply] at hw
    rw [hv] at hw
    exact hw.trans hσ
  choose U x σ hU ha using haff
  have hopen : ∀ k, ∃ W : X.Opens, IsCompact (W : Set X) ∧
      (abelianSheafSectionSupport F ((smallEtalePullback f).obj (U k)) (σ k).val :
        Set ((smallEtalePullback f).obj (U k)).left) ⊆
          (pullback.snd (U k).hom f) ⁻¹' (W : Set X) := by
    intro k
    letI : IsAffine (U k).left := hU k
    exact etaleLowerShriekStalk_affineRepresentative_support f F (U k) (σ k)
  choose Wk hWk hsub using hopen
  let W : X.Opens := ⨆ k, Wk k
  have hW : IsCompact (W : Set X) := by
    simpa only [W, TopologicalSpace.Opens.coe_iSup] using isCompact_iUnion hWk
  refine ⟨W, hW, ?_⟩
  intro k
  have hs : (abelianSheafSectionSupport F ((smallEtalePullback f).obj (U k))
      (σ k).val : Set ((smallEtalePullback f).obj (U k)).left) ⊆
      (pullback.snd (U k).hom f) ⁻¹' (W : Set X) := by
    intro z hz
    exact (show Wk k ≤ W from le_iSup Wk k) (hsub k hz)
  have hrange : Set.range ((openImmersionPullback W.ι f).app (U k)).left =
      (pullback.snd (U k).hom f) ⁻¹' (W : Set X) := by
    simp [openImmersionPullback, MorphismProperty.Over.pullback_map_left,
      Scheme.Pullback.range_map, Scheme.Opens.range_ι]
  obtain ⟨τ, hτ⟩ := compactSupportSectionsOpenImmersion_exists_of_support_subset
    W.ι f F (U k) (σ k) (hrange.symm ▸ hs)
  refine ⟨U k, x k, σ k, τ, hU k, hs, hτ, ?_⟩
  let α := (etaleLowerShriekOpenImmersion W.ι f).app F
  have hn := ConcreteCategory.congr_hom
    (p.toPresheafFiber_naturality α.hom (U k) (x k)) τ
  simp only [AddCommGrpCat.comp_apply] at hn
  change (p.presheafFiber.map α.hom)
    ((p.toPresheafFiber (U k) (x k)
      ((etaleLowerShriek (W.ι ≫ f)).obj
        ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F)).obj) τ) = _
  change _ = (p.toPresheafFiber (U k) (x k) H.obj)
    (compactSupportSectionsOpenImmersion W.ι f F (U k) τ) at hn
  rw [hτ] at hn
  exact hn.trans (ha k)

/-- Compact support on the geometric fibre is contained in the pullback of
some quasi-compact open of the original source, not merely a fibre open. -/
theorem etaleLowerShriekStalk_quasiCompactSource_fiber_support
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (t : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    ∃ W : X.Opens, IsCompact (W : Set X) ∧
      (abelianSheafSectionSupport
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f)) t.val : Set (globalEtale (pullback ybar.hom f)).left) ⊆
          Set.range (geometricFiberOpenImmersion f ybar W.ι).left := by
  let Z := abelianSheafSectionSupport
    (abelianPullbackAlong (pullback.snd ybar.hom f) F)
    (globalEtale (pullback ybar.hom f)) t.val
  letI : ClosedSubset.IsProperOver (geometricFiberOverField f ybar).hom Z := t.property
  have hZ : IsCompact (Z : Set (globalEtale (pullback ybar.hom f)).left) :=
    properSupport_isCompact (geometricFiberOverField f ybar).hom Z
  obtain ⟨W, hW, hZW⟩ := compactSubset_exists_quasiCompactOpen
    ((pullback.snd ybar.hom f) '' (Z : Set (globalEtale (pullback ybar.hom f)).left))
    (hZ.image (pullback.snd ybar.hom f).continuous)
  refine ⟨W, hW, ?_⟩
  intro z hz
  have hw := hZW (Set.mem_image_of_mem _ hz)
  obtain ⟨w, hw⟩ := (Scheme.Opens.range_ι W).ge hw
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_geometricFiberOpenImmersion f ybar W.ι) z w hw.symm
  exact ⟨v, hv⟩

/-- With the canonical coefficient identification, every fibre section lifts
from a quasi-compact open of the original source. -/
theorem etaleLowerShriekStalk_quasiCompactSource_fiber_preimage
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (t : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    ∃ W : X.Opens, IsCompact (W : Set X) ∧
      ∃ s : globalSectionsCompactSupportSubgroup (geometricFiberOverField (W.ι ≫ f) ybar)
        (abelianPullbackAlong (pullback.snd ybar.hom (W.ι ≫ f))
          ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F)),
        globalSectionsCompactSupportOpenImmersion
          (geometricFiberOpenImmersion f ybar W.ι)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)
          (globalSectionsCompactSupportMapIso (geometricFiberOverField (W.ι ≫ f) ybar)
            (geometricFiberOpenImmersionSheafIso f ybar W.ι F) s) = t := by
  obtain ⟨W, hW, ht⟩ :=
    etaleLowerShriekStalk_quasiCompactSource_fiber_support f ybar F t
  obtain ⟨τ, hτ⟩ := globalSectionsCompactSupportOpenImmersion_exists_of_support_subset
    (geometricFiberOpenImmersion f ybar W.ι)
    (abelianPullbackAlong (pullback.snd ybar.hom f) F) t ht
  let e := geometricFiberOpenImmersionSheafIso f ybar W.ι F
  refine ⟨W, hW, globalSectionsCompactSupportMapIso
    (geometricFiberOverField (W.ι ≫ f) ybar) e.symm τ, ?_⟩
  have he := stalkCompactSupportMapIso_symm_apply
    (geometricFiberOverField (W.ι ≫ f) ybar) e τ
  exact (congrArg (globalSectionsCompactSupportOpenImmersion
    (geometricFiberOpenImmersion f ybar W.ι)
    (abelianPullbackAlong (pullback.snd ybar.hom f) F)) he).trans hτ


/-- Simultaneous lifting to one quasi-compact source open reduces global
injectivity to injectivity on all such opens. -/
theorem etaleLowerShriekStalkToCompactSupport_injective_of_quasiCompactSource
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : ∀ (W : X.Opens), IsCompact (W : Set X) →
      Function.Injective (etaleLowerShriekStalkToCompactSupport (W.ι ≫ f) ybar
        ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F))) :
    Function.Injective (etaleLowerShriekStalkToCompactSupport f ybar F) := by
  intro a b hab
  obtain ⟨W, hW, hl⟩ := etaleLowerShriekStalk_quasiCompactSource_representative
    f ybar F 2 (fun k => if k = 0 then a else b)
  obtain ⟨U, x, σ, τ, _, _, _, ha⟩ := hl 0
  obtain ⟨V, z, ρ, υ, _, _, _, hb⟩ := hl 1
  simp only [ite_true] at ha
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at hb
  rw [← ha, ← hb] at hab ⊢
  exact congrArg _
    (etaleLowerShriekStalkToCompactSupport_openImmersion_injective_on_image
      f ybar W.ι F (h W hW) _ _ hab)

/-- Fibre support lifting and the open-image square reduce surjectivity to
quasi-compact opens of the original source. -/
theorem etaleLowerShriekStalkToCompactSupport_surjective_of_quasiCompactSource
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : ∀ (W : X.Opens), IsCompact (W : Set X) →
      Function.Surjective (etaleLowerShriekStalkToCompactSupport (W.ι ≫ f) ybar
        ((etaleRestrictionSheaf W.ι AddCommGrpCat.{u}).obj F))) :
    Function.Surjective (etaleLowerShriekStalkToCompactSupport f ybar F) := by
  intro t
  obtain ⟨W, hW, s, hs⟩ :=
    etaleLowerShriekStalk_quasiCompactSource_fiber_preimage f ybar F t
  obtain ⟨a, ha⟩ :=
    etaleLowerShriekStalkToCompactSupport_openImmersion_surjective_on_image
      f ybar W.ι F (h W hW) s
  exact ⟨a, ha.trans hs⟩

end QuasiCompactSourceReduction

end AlgebraicGeometry.Scheme.Etale

end
