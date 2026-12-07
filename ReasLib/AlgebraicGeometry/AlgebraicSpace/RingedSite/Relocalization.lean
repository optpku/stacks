module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PullbackLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesLocalization

/-! # Relocalization of spaces-étale ringed-topos morphisms

Commutative squares with étale vertical arrows identify conjugate morphisms with
localization at the canonical arrow into the base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open RingedSite.ToposHom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {U V X Y : AlgebraicSpace S}
variable (p : U ⟶ X) (g : U ⟶ V) (f : X ⟶ Y) (q : V ⟶ Y)
variable [Etale p] [Etale q]

/-- The spaces-étale morphism of `g`, transported along the identifications
`(U_spaces,étale, 𝒪_U) ≅ localization of X at U` and
`(V_spaces,étale, 𝒪_V) ≅ localization of Y at V`. -/
def spacesEtaleRelocalizeConjugate (hcomm : p ≫ f = g ≫ q) :
    RingedSite.ToposHom
      ((spacesRingedSite X).localization (spacesEtaleSite.mk p))
      ((spacesRingedSite Y).localization (spacesEtaleSite.mk q)) :=
  @RingedSite.ToposHom.comp
      ((spacesRingedSite X).localization (spacesEtaleSite.mk p))
      (spacesRingedSite U)
      ((spacesRingedSite Y).localization (spacesEtaleSite.mk q)) _ _ _
      (spacesEtaleLocalizationIso_inv_toToposHom p)
      (@RingedSite.ToposHom.comp (spacesRingedSite U) (spacesRingedSite V)
        ((spacesRingedSite Y).localization (spacesEtaleSite.mk q)) _ _ _
        (spacesRingedToposHom g) (spacesEtaleLocalizationIso_hom_toToposHom q))

/-- The site functor of the conjugate of `g_spaces,étale`. -/
def spacesEtaleRelocalizeSiteLeft (hcomm : p ≫ f = g ≫ q) :
    Over (spacesEtaleSite.mk q) ⥤ Over (spacesEtaleSite.mk p) :=
  spacesEtaleLocalizationInverse q ⋙
    spacesEtalePullback g ⋙ spacesEtaleLocalizationFunctor p

/-- The site functor of the localization of `f_spaces,étale` at `c`. -/
def spacesEtaleRelocalizeSiteRight (hcomm : p ≫ f = g ≫ q) :
    Over (spacesEtaleSite.mk q) ⥤ Over (spacesEtaleSite.mk p) :=
  Over.post (spacesEtalePullback f) ⋙
    Over.Site.pullbackFunctor (spacesEtalePullbackLift p g f q hcomm)

/-- The conjugate site functor of `g` is continuous on spaces-étale slice topologies. -/
instance instIsContinuous_spacesEtaleRelocalizeSiteLeft (hcomm : p ≫ f = g ≫ q) :
    (spacesEtaleRelocalizeSiteLeft p g f q hcomm).IsContinuous
      ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
      ((spacesEtaleTopology X).over (spacesEtaleSite.mk p)) :=
  by
    letI := Functor.isContinuous_comp (spacesEtalePullback g)
      (spacesEtaleLocalizationFunctor p)
      (spacesEtaleTopology V) (spacesEtaleTopology U)
      ((spacesEtaleTopology X).over (spacesEtaleSite.mk p))
    exact Functor.isContinuous_comp
      (spacesEtaleLocalizationInverse q)
      (spacesEtalePullback g ⋙ spacesEtaleLocalizationFunctor p)
      ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
      (spacesEtaleTopology V)
      ((spacesEtaleTopology X).over (spacesEtaleSite.mk p))

/-- The localization site functor of `f` at `c` is continuous on spaces-étale slice topologies. -/
instance instIsContinuous_spacesEtaleRelocalizeSiteRight (hcomm : p ≫ f = g ≫ q) :
    (spacesEtaleRelocalizeSiteRight p g f q hcomm).IsContinuous
      ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
      ((spacesEtaleTopology X).over (spacesEtaleSite.mk p)) :=
  Functor.isContinuous_comp (Over.post (spacesEtalePullback f))
    (Over.Site.pullbackFunctor (spacesEtalePullbackLift p g f q hcomm))
    ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
    ((spacesEtaleTopology X).over ((spacesEtalePullback f).obj (spacesEtaleSite.mk q)))
    ((spacesEtaleTopology X).over (spacesEtaleSite.mk p))

/-- The underlying space of the conjugate site functor at `W` is `W ×_V U`. -/
theorem spacesEtaleRelocalizeSiteLeft_obj_left_left (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    ((spacesEtaleRelocalizeSiteLeft p g f q hcomm).obj W).left.left =
      pullback W.hom.left g :=
  rfl

/-- The underlying space of the localized site functor at `W` is the fibre product along `c`. -/
theorem spacesEtaleRelocalizeSiteRight_obj_left_left (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    ((spacesEtaleRelocalizeSiteRight p g f q hcomm).obj W).left.left =
      (pullback ((Over.post (spacesEtalePullback f)).obj W).hom
        (spacesEtalePullbackLift p g f q hcomm)).left :=
  rfl

/-- The algebraic-space fibre product of `W ×_Y X` along `c`. -/
private def spacesEtaleRelocalizePalg (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) : AlgebraicSpace S :=
  pullback ((Over.post (spacesEtalePullback f)).obj W).hom.left
    (spacesEtalePullbackLift p g f q hcomm).left

/-- The structure morphism of the fibre product of `W ×_Y X` along `c`. -/
private def spacesEtaleRelocalizePalgHom (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    spacesEtaleRelocalizePalg p g f q hcomm W ⟶ X :=
  pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left
      (spacesEtalePullbackLift p g f q hcomm).left ≫ p

set_option backward.isDefEq.respectTransparency false in
/-- The fibre product of `W ×_Y X` along `c` is étale over `X`. -/
private instance instEtale_spacesEtaleRelocalizePalgHom (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    Etale (spacesEtaleRelocalizePalgHom p g f q hcomm W) := by
  let A := (Over.post (spacesEtalePullback f)).obj W
  letI : Etale A.left.hom := A.left.prop
  letI : Etale ((spacesEtalePullback f).obj (spacesEtaleSite.mk q)).hom :=
    ((spacesEtalePullback f).obj (spacesEtaleSite.mk q)).prop
  letI : Etale A.hom.left := Etale.of_comp_eq A.left.hom
    ((spacesEtalePullback f).obj (spacesEtaleSite.mk q)).hom A.hom.left (MorphismProperty.Over.w A.hom)
  change Etale (pullback.snd A.hom.left (spacesEtalePullbackLift p g f q hcomm).left ≫ p)
  infer_instance

/-- The fibre product of `W ×_Y X` along `c`, as an object of `X_spaces,étale`. -/
private def spacesEtaleRelocalizePalgSite (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) : spacesEtaleSite X :=
  spacesEtaleSite.mk (spacesEtaleRelocalizePalgHom p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The projections to the two factors of the iterated base change agree over the base. -/
private theorem spacesEtaleRelocalizeToPalg_inner_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.fst W.hom.left g) ≫ W.left.hom =
      (pullback.snd W.hom.left g ≫ p) ≫ f := by
  simp only [← MorphismProperty.Over.w W.hom, spacesEtaleSite.mk_hom]
  rw [← Category.assoc, pullback.condition,
    Category.assoc, ← hcomm, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map to the base change lies over the induced pullback arrow. -/
private theorem spacesEtaleRelocalizeToPalg_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.lift (pullback.fst W.hom.left g)
      (pullback.snd W.hom.left g ≫ p) (spacesEtaleRelocalizeToPalg_inner_w p g f q hcomm W)) ≫ ((Over.post (spacesEtalePullback f)).obj W).hom.left =
      (pullback.snd W.hom.left g) ≫ (spacesEtalePullbackLift p g f q hcomm).left := by
  apply pullback.hom_ext
  · simp [Over.post, MorphismProperty.Over.pullback_map_left, Category.assoc,
      spacesEtalePullbackLift, pullback.condition]
  · simp [Over.post, MorphismProperty.Over.pullback_map_left, Category.assoc,
      spacesEtalePullbackLift]

/-- The comparison from `W ×_V U` to the fibre product of `W ×_Y X` along `c`. -/
private def spacesEtaleRelocalizeToPalg (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    pullback W.hom.left g ⟶ spacesEtaleRelocalizePalg p g f q hcomm W :=
  pullback.lift
    (pullback.lift (pullback.fst W.hom.left g)
      (pullback.snd W.hom.left g ≫ p) (spacesEtaleRelocalizeToPalg_inner_w p g f q hcomm W))
    (pullback.snd W.hom.left g) (spacesEtaleRelocalizeToPalg_w p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison projections agree over the upper target. -/
private theorem spacesEtaleRelocalizeFromPalg_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left ≫ pullback.fst W.left.hom f) ≫ W.hom.left =
      (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) ≫ g := by
  have h := congrArg (fun k => k ≫ pullback.fst q f)
    (pullback.condition (f := ((Over.post (spacesEtalePullback f)).obj W).hom.left)
      (g := (spacesEtalePullbackLift p g f q hcomm).left))
  simpa [Over.post, MorphismProperty.Over.pullback_map_left, Category.assoc,
    spacesEtalePullbackLift] using h

/-- The comparison from the fibre product of `W ×_Y X` along `c` to `W ×_V U`. -/
private def spacesEtaleRelocalizeFromPalg (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    spacesEtaleRelocalizePalg p g f q hcomm W ⟶ pullback W.hom.left g :=
  pullback.lift
    (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left
        (spacesEtalePullbackLift p g f q hcomm).left ≫
      pullback.fst W.left.hom f)
    (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left
      (spacesEtalePullbackLift p g f q hcomm).left) (spacesEtaleRelocalizeFromPalg_w p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of the algebraic-space pullback commutes with its structure map. -/
private theorem spacesEtaleRelocalizePalgSiteLift_fst_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) ≫
        ((Over.post (spacesEtalePullback f)).obj W).left.hom =
      spacesEtaleRelocalizePalgHom p g f q hcomm W := by
  let A := (Over.post (spacesEtalePullback f)).obj W
  let c := spacesEtalePullbackLift p g f q hcomm
  change pullback.fst A.hom.left c.left ≫ A.left.hom =
    pullback.snd A.hom.left c.left ≫ p
  rw [← MorphismProperty.Over.w A.hom, ← Category.assoc, pullback.condition, Category.assoc]
  rw [MorphismProperty.Over.w c]
  rfl

/-- The second projection of the algebraic-space pullback commutes with its structure map. -/
private theorem spacesEtaleRelocalizePalgSiteLift_snd_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) ≫ (spacesEtaleSite.mk p).hom =
      spacesEtaleRelocalizePalgHom p g f q hcomm W := by
  rfl

/-- The two projections in the étale site agree over their common target. -/
private theorem spacesEtaleRelocalizePalgSiteLift_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (MorphismProperty.Over.homMk
      (A := spacesEtaleRelocalizePalgSite p g f q hcomm W)
      (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) (spacesEtaleRelocalizePalgSiteLift_fst_w p g f q hcomm W)) ≫ ((Over.post (spacesEtalePullback f)).obj W).hom =
      (MorphismProperty.Over.homMk
      (A := spacesEtaleRelocalizePalgSite p g f q hcomm W)
      (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) (spacesEtaleRelocalizePalgSiteLift_snd_w p g f q hcomm W)) ≫ (spacesEtalePullbackLift p g f q hcomm) := by
  apply MorphismProperty.Over.Hom.ext
  exact pullback.condition

/-- The morphism in `X_spaces,étale` from the algebraic-space fibre product along `c`
to the created site pullback. -/
private def spacesEtaleRelocalizePalgSiteLift (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    spacesEtaleRelocalizePalgSite p g f q hcomm W ⟶
      pullback ((Over.post (spacesEtalePullback f)).obj W).hom
        (spacesEtalePullbackLift p g f q hcomm) :=
  pullback.lift
    (MorphismProperty.Over.homMk
      (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) (spacesEtaleRelocalizePalgSiteLift_fst_w p g f q hcomm W))
    (MorphismProperty.Over.homMk
      (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left (spacesEtalePullbackLift p g f q hcomm).left) (spacesEtaleRelocalizePalgSiteLift_snd_w p g f q hcomm W))
    (spacesEtaleRelocalizePalgSiteLift_w p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison to the site pullback preserves the fst projection. -/
@[reassoc (attr := simp)]
private theorem spacesEtaleRelocalizePalgSiteLift_fst (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left ≫
        (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom
          (spacesEtalePullbackLift p g f q hcomm)).left =
      pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom.left
        (spacesEtalePullbackLift p g f q hcomm).left := by
  unfold spacesEtaleRelocalizePalgSiteLift
  rw [← MorphismProperty.Comma.comp_left, pullback.lift_fst]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison to the site pullback preserves the snd projection. -/
@[reassoc (attr := simp)]
private theorem spacesEtaleRelocalizePalgSiteLift_snd (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left ≫
        (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom
          (spacesEtalePullbackLift p g f q hcomm)).left =
      pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom.left
        (spacesEtalePullbackLift p g f q hcomm).left := by
  unfold spacesEtaleRelocalizePalgSiteLift
  rw [← MorphismProperty.Comma.comp_left, pullback.lift_snd]
  rfl

/-- The underlying maps of the created pullback cone commute. -/
private theorem spacesEtaleRelocalizeSitePullbackToPalg_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left ≫ ((Over.post (spacesEtalePullback f)).obj W).hom.left =
      (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left ≫ (spacesEtalePullbackLift p g f q hcomm).left := by
  have h := (pullback.condition
    (f := ((Over.post (spacesEtalePullback f)).obj W).hom)
    (g := spacesEtalePullbackLift p g f q hcomm))
  exact congrArg (fun k => k.left) h

/-- The comparison from the created site pullback to the algebraic-space fibre product
along `c`. -/
private def spacesEtaleRelocalizeSitePullbackToPalg (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (pullback ((Over.post (spacesEtalePullback f)).obj W).hom
        (spacesEtalePullbackLift p g f q hcomm)).left ⟶
      spacesEtaleRelocalizePalg p g f q hcomm W :=
  pullback.lift
    (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom
      (spacesEtalePullbackLift p g f q hcomm)).left
    (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom
      (spacesEtalePullbackLift p g f q hcomm)).left
    (spacesEtaleRelocalizeSitePullbackToPalg_w p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The forward and reverse pullback comparisons compose to the identity. -/
private theorem spacesEtaleRelocalizeAssociator_hom_inv_id (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
      (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left ≫
      eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W).symm) ≫
      (eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeSitePullbackToPalg p g f q hcomm W ≫
      spacesEtaleRelocalizeFromPalg p g f q hcomm W ≫
      eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W).symm) = 𝟙 _ := by
  change (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
      (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) ≫
      (spacesEtaleRelocalizeSitePullbackToPalg p g f q hcomm W ≫
        spacesEtaleRelocalizeFromPalg p g f q hcomm W) = 𝟙 _
  apply pullback.hom_ext
  · simp [spacesEtaleRelocalizeToPalg, spacesEtaleRelocalizeFromPalg,
      spacesEtaleRelocalizeSitePullbackToPalg, Category.assoc]
  · simp [spacesEtaleRelocalizeToPalg, spacesEtaleRelocalizeFromPalg,
      spacesEtaleRelocalizeSitePullbackToPalg, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The reverse and forward pullback comparisons compose to the identity. -/
private theorem spacesEtaleRelocalizeAssociator_inv_hom_id (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeSitePullbackToPalg p g f q hcomm W ≫
      spacesEtaleRelocalizeFromPalg p g f q hcomm W ≫
      eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W).symm) ≫
      (eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
      (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left ≫
      eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W).symm) = 𝟙 _ := by
  change (spacesEtaleRelocalizeSitePullbackToPalg p g f q hcomm W ≫
      spacesEtaleRelocalizeFromPalg p g f q hcomm W) ≫
      (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
        (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) = 𝟙 _
  let F := MorphismProperty.Over.forget (@Etale S) ⊤ X ⋙ Over.forget X
  letI := spacesEtaleGeometricForget_preservesFiniteLimits X
  apply ((IsPullback.of_hasPullback
    ((Over.post (spacesEtalePullback f)).obj W).hom
    (spacesEtalePullbackLift p g f q hcomm)).map F).hom_ext
  · change _ ≫ (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left = (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left
    simp only [Category.assoc, spacesEtaleRelocalizePalgSiteLift_fst]
    apply pullback.hom_ext
    · simp [spacesEtaleRelocalizeToPalg, spacesEtaleRelocalizeFromPalg,
        spacesEtaleRelocalizeSitePullbackToPalg, Category.assoc]
    · simp only [Category.assoc, spacesEtaleRelocalizeToPalg,
        spacesEtaleRelocalizeFromPalg, spacesEtaleRelocalizeSitePullbackToPalg,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd]
      exact (MorphismProperty.Over.w (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm))).trans
        (MorphismProperty.Over.w (pullback.fst ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm))).symm
  · change _ ≫ (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left = (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left
    simp [spacesEtaleRelocalizeToPalg, spacesEtaleRelocalizeFromPalg,
      spacesEtaleRelocalizeSitePullbackToPalg, Category.assoc]

/-- The algebraic-space associator identifying `W ×_V U` with the created site pullback. -/
private def spacesEtaleRelocalizeAssociator (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    ((spacesEtaleRelocalizeSiteLeft p g f q hcomm).obj W).left.left ≅
      ((spacesEtaleRelocalizeSiteRight p g f q hcomm).obj W).left.left where
  hom :=
    eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
      (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left ≫
      eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W).symm
  inv :=
    eqToHom (spacesEtaleRelocalizeSiteRight_obj_left_left p g f q hcomm W) ≫
      spacesEtaleRelocalizeSitePullbackToPalg p g f q hcomm W ≫
      spacesEtaleRelocalizeFromPalg p g f q hcomm W ≫
      eqToHom (spacesEtaleRelocalizeSiteLeft_obj_left_left p g f q hcomm W).symm
  hom_inv_id := spacesEtaleRelocalizeAssociator_hom_inv_id p g f q hcomm W
  inv_hom_id := spacesEtaleRelocalizeAssociator_inv_hom_id p g f q hcomm W

set_option backward.isDefEq.respectTransparency false in
/-- The pullback associator commutes with the maps to the lower source. -/
private theorem spacesEtaleRelocalizeFunctorIsoApp_base_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (spacesEtaleRelocalizeAssociator p g f q hcomm W).hom ≫ ((spacesEtaleRelocalizeSiteRight p g f q hcomm).obj W).left.hom =
      ((spacesEtaleRelocalizeSiteLeft p g f q hcomm).obj W).left.hom := by
  have hw := MorphismProperty.Over.w
    (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom
      (spacesEtalePullbackLift p g f q hcomm))
  change (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left ≫ p = _ at hw
  change (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
    (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) ≫
      (pullback ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).hom = pullback.snd W.hom.left g ≫ p
  rw [← hw]
  simp [spacesEtaleRelocalizeToPalg, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback associator commutes with the slice structure arrows. -/
private theorem spacesEtaleRelocalizeFunctorIsoApp_slice_w (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (MorphismProperty.Over.isoMk (spacesEtaleRelocalizeAssociator p g f q hcomm W)
      (spacesEtaleRelocalizeFunctorIsoApp_base_w p g f q hcomm W)).hom ≫ ((spacesEtaleRelocalizeSiteRight p g f q hcomm).obj W).hom =
      ((spacesEtaleRelocalizeSiteLeft p g f q hcomm).obj W).hom := by
  apply MorphismProperty.Over.Hom.ext
  change (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
    (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) ≫
      (pullback.snd ((Over.post (spacesEtalePullback f)).obj W).hom (spacesEtalePullbackLift p g f q hcomm)).left = pullback.snd W.hom.left g
  simp [spacesEtaleRelocalizeToPalg, Category.assoc]

-- Local declaration justification (metaprogramming implementation): Export the private
-- component for use in the exposed natural isomorphism without adding a public component API.
set_option backward.privateInPublic true in
/-- Objectwise pullback-associator isomorphism between the two site functors. -/
private def spacesEtaleRelocalizeFunctorIsoApp (hcomm : p ≫ f = g ≫ q)
    (W : Over (spacesEtaleSite.mk q)) :
    (spacesEtaleRelocalizeSiteLeft p g f q hcomm).obj W ≅
      (spacesEtaleRelocalizeSiteRight p g f q hcomm).obj W :=
  Over.isoMk
    (MorphismProperty.Over.isoMk (spacesEtaleRelocalizeAssociator p g f q hcomm W)
      (spacesEtaleRelocalizeFunctorIsoApp_base_w p g f q hcomm W))
    (spacesEtaleRelocalizeFunctorIsoApp_slice_w p g f q hcomm W)

set_option backward.isDefEq.respectTransparency false in
/-- The component pullback comparisons commute with morphisms in the target slice. -/
private theorem spacesEtaleRelocalizeFunctorIso_naturality (hcomm : p ≫ f = g ≫ q)
    {W W' : Over (spacesEtaleSite.mk q)} (i : W ⟶ W') :
    (spacesEtaleRelocalizeSiteLeft p g f q hcomm).map i ≫
        (spacesEtaleRelocalizeFunctorIsoApp p g f q hcomm W').hom =
      (spacesEtaleRelocalizeFunctorIsoApp p g f q hcomm W).hom ≫
        (spacesEtaleRelocalizeSiteRight p g f q hcomm).map i := by
  apply Over.OverMorphism.ext
  apply MorphismProperty.Over.Hom.ext
  let c := spacesEtalePullbackLift p g f q hcomm
  let A := (Over.post (spacesEtalePullback f)).obj W
  let A' := (Over.post (spacesEtalePullback f)).obj W'
  have hfst : (((spacesEtaleRelocalizeSiteRight p g f q hcomm).map i).left).left ≫
      (pullback.fst A'.hom c).left =
      (pullback.fst A.hom c).left ≫ ((spacesEtalePullback f).map i.left).left := by
    rw [← MorphismProperty.Comma.comp_left]
    change (pullback.lift _ _ _ ≫ pullback.fst A'.hom c).left = _
    rw [pullback.lift_fst]
    rfl
  have hsnd : (((spacesEtaleRelocalizeSiteRight p g f q hcomm).map i).left).left ≫
      (pullback.snd A'.hom c).left = (pullback.snd A.hom c).left := by
    rw [← MorphismProperty.Comma.comp_left]
    change (pullback.lift _ _ _ ≫ pullback.snd A'.hom c).left = _
    rw [pullback.lift_snd]
  let F := MorphismProperty.Over.forget (@Etale S) ⊤ X ⋙ Over.forget X
  letI := spacesEtaleGeometricForget_preservesFiniteLimits X
  apply ((IsPullback.of_hasPullback A'.hom c).map F).hom_ext
  · change (((spacesEtaleRelocalizeSiteLeft p g f q hcomm).map i).left).left ≫
        (spacesEtaleRelocalizeToPalg p g f q hcomm W' ≫
          (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W').left) ≫
            (pullback.fst A'.hom c).left =
      (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
        (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) ≫
          (((spacesEtaleRelocalizeSiteRight p g f q hcomm).map i).left).left ≫
            (pullback.fst A'.hom c).left
    rw [hfst]
    dsimp only [A, A', c]
    simp only [Category.assoc, spacesEtaleRelocalizePalgSiteLift_fst,
      spacesEtaleRelocalizePalgSiteLift_fst_assoc]
    apply pullback.hom_ext
    · simp [spacesEtaleRelocalizeSiteLeft, spacesEtaleLocalizationFunctor,
        spacesEtaleRestriction, spacesEtaleLocalizationInverse, MorphismProperty.Over.mk,
        spacesEtaleRelocalizeToPalg, MorphismProperty.Over.pullback_map_left,
        Category.assoc]
    · simp [spacesEtaleRelocalizeSiteLeft, spacesEtaleLocalizationFunctor,
        spacesEtaleRestriction, spacesEtaleLocalizationInverse, MorphismProperty.Over.mk,
        spacesEtaleRelocalizeToPalg, MorphismProperty.Over.pullback_map_left,
        Category.assoc]
  · change (((spacesEtaleRelocalizeSiteLeft p g f q hcomm).map i).left).left ≫
        (spacesEtaleRelocalizeToPalg p g f q hcomm W' ≫
          (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W').left) ≫
            (pullback.snd A'.hom c).left =
      (spacesEtaleRelocalizeToPalg p g f q hcomm W ≫
        (spacesEtaleRelocalizePalgSiteLift p g f q hcomm W).left) ≫
          (((spacesEtaleRelocalizeSiteRight p g f q hcomm).map i).left).left ≫
            (pullback.snd A'.hom c).left
    rw [hsnd]
    dsimp only [A, A', c]
    simp [spacesEtaleRelocalizeToPalg, spacesEtaleRelocalizeSiteLeft,
      spacesEtaleLocalizationFunctor, spacesEtaleRestriction, spacesEtaleLocalizationInverse, MorphismProperty.Over.mk, MorphismProperty.Over.pullback_map_left,
      Category.assoc]

-- Local declaration justification (metaprogramming implementation): The exposed natural
-- isomorphism uses a private component construction, keeping the pullback implementation private.
set_option backward.privateInPublic true in
/-- Pullback associator identifying the site functor of the conjugate of `g` with the site
functor of the localization of `f` at `c`. -/
def spacesEtaleRelocalizeFunctorIso (hcomm : p ≫ f = g ≫ q) :
    spacesEtaleRelocalizeSiteLeft p g f q hcomm ≅
      spacesEtaleRelocalizeSiteRight p g f q hcomm := by
  exact NatIso.ofComponents (spacesEtaleRelocalizeFunctorIsoApp p g f q hcomm)
    (fun i => by exact spacesEtaleRelocalizeFunctorIso_naturality p g f q hcomm i)

/-- Direct-image comparison between the conjugate of `g_spaces,étale` and the continuous
pullback presentation of the localization of `f_spaces,étale` at `c`. -/
def spacesEtaleRelocalizeIso_homIso (hcomm : p ≫ f = g ≫ q) :
    (spacesEtaleRelocalizeConjugate p g f q hcomm).toTopos.pushforward ≅
      (spacesRingedHom.localizationAt f (spacesEtaleSite.mk q)
        (spacesEtalePullbackLift p g f q hcomm)).toTopos.pushforward :=
  Functor.sheafPushforwardContinuousIso
      (spacesEtaleRelocalizeFunctorIso p g f q hcomm) (Type u)
      ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
      ((spacesEtaleTopology X).over (spacesEtaleSite.mk p)) ≪≫
    (Functor.isoWhiskerRight
        (Over.Site.DirectImage.pullbackPresentation (spacesEtaleTopology X)
          (spacesEtalePullbackLift p g f q hcomm))
        ((Over.post (spacesEtalePullback f)).sheafPushforwardContinuous (Type u)
          ((spacesEtaleTopology Y).over (spacesEtaleSite.mk q))
          ((spacesEtaleTopology X).over
            ((spacesEtalePullback f).obj (spacesEtaleSite.mk q))))).symm

/-- The direct-image comparison respects the structure-sheaf maps. -/
private theorem spacesEtaleRelocalizeIso_comm (hcomm : p ≫ f = g ≫ q) :
    (spacesEtaleRelocalizeConjugate p g f q hcomm).directStructureMap ≫
        (MorphismOfTopoiIn.ringDirectImageNatTrans
          (spacesEtaleRelocalizeIso_homIso p g f q hcomm).hom).app
            ((spacesRingedSite X).localization (spacesEtaleSite.mk p)).structureSheaf =
      (spacesRingedHom.localizationAt f (spacesEtaleSite.mk q)
        (spacesEtalePullbackLift p g f q hcomm)).directStructureMap :=
  sorry

/-- The conjugate spaces-étale ringed-topos morphism is canonically 2-isomorphic to
localization along the induced arrow into the base change. -/
def spacesEtaleRelocalizeIso (hcomm : p ≫ f = g ≫ q) :
    @RingedSite.ToposHom.TwoIso
      ((spacesRingedSite X).localization (spacesEtaleSite.mk p))
      ((spacesRingedSite Y).localization (spacesEtaleSite.mk q)) _ _
      (spacesEtaleRelocalizeConjugate p g f q hcomm)
      (spacesRingedHom.localizationAt f (spacesEtaleSite.mk q)
        (spacesEtalePullbackLift p g f q hcomm)) where
  homIso := spacesEtaleRelocalizeIso_homIso p g f q hcomm
  comm := by exact spacesEtaleRelocalizeIso_comm p g f q hcomm

/-- The forward comparison cell from the conjugate morphism to its localization. -/
def spacesEtaleRelocalizeIso_hom (hcomm : p ≫ f = g ≫ q) :
    @RingedSite.ToposHom.TwoMorphism
      ((spacesRingedSite X).localization (spacesEtaleSite.mk p))
      ((spacesRingedSite Y).localization (spacesEtaleSite.mk q)) _ _
      (spacesEtaleRelocalizeConjugate p g f q hcomm)
      (spacesRingedHom.localizationAt f (spacesEtaleSite.mk q)
        (spacesEtalePullbackLift p g f q hcomm)) :=
  (spacesEtaleRelocalizeIso p g f q hcomm).hom


end AlgebraicGeometry.AlgebraicSpace
