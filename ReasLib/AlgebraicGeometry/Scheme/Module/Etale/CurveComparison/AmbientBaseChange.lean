module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientAssociatedSheaf
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import Mathlib.CategoryTheory.Sites.Point.Category
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable (f : X ⟶ Y) (xbar : GeometricPoint X)

set_option backward.isDefEq.respectTransparency false in
/-- The small-site fiber comparison uses actual pullback projection/lift, uniformly in coefficients. -/
def siteFiberBaseChangeIso : smallEtalePullback f ⋙ (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber ≅
    (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).fiber :=
  NatIso.ofComponents
    (fun V ↦
      { hom := TypeCat.ofHom fun a ↦ Over.homMk (a.left ≫ pullback.fst V.hom f) (by
          change (a.left ≫ pullback.fst V.hom f) ≫ V.hom = xbar.hom ≫ f
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (fun k ↦ k ≫ f) (Over.w a))
        inv := TypeCat.ofHom fun b ↦ Over.homMk (pullback.lift b.left xbar.hom (by exact Over.w b)) (by
          exact pullback.lift_snd _ _ _)
        hom_inv_id := by
          ext a
          apply Over.OverMorphism.ext
          apply pullback.hom_ext
          · simp
          · simpa using (Over.w a).symm
        inv_hom_id := by
          ext b
          simp })
    (by
      intro V W h
      ext a
      apply Over.OverMorphism.ext
      change (a.left ≫ ((smallEtalePullback f).map h).left) ≫
          pullback.fst W.hom f = (a.left ≫ pullback.fst V.hom f) ≫ h.left
      simp [Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The small-site and finite-site lift maps agree by the inverse laws of their common projection. -/
theorem siteFiberBaseChangeIso_inv_finite (V : FiniteEtale Y)
    (b : (GeometricPoint.finiteFiber (GeometricPoint.map xbar f)).obj V) :
    (siteFiberBaseChangeIso f xbar).inv.app ((FiniteEtale.toEtale Y).obj V) b =
      (finiteFiberBaseChangeIso f xbar).inv.app V b := by
  let t := finiteFiberBaseChangeIso f xbar
  have h : (t.app V).hom ((t.app V).inv b) = b :=
    congrArg (fun k ↦ k b) (t.app V).inv_hom_id
  calc
    _ = (siteFiberBaseChangeIso f xbar).inv.app ((FiniteEtale.toEtale Y).obj V)
        ((t.app V).hom ((t.app V).inv b)) := congrArg _ h.symm
    _ = _ := ((siteFiberBaseChangeIso f xbar).app ((FiniteEtale.toEtale Y).obj V)).toEquiv.left_inv _

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a pointing back intertwines the conjugate finite-fiber action. -/
theorem siteFiberBaseChangeIso_inv_equivariant (V : FiniteEtale Y)
    (b : (GeometricPoint.finiteFiber (GeometricPoint.map xbar f)).obj V)
    (g : Aut (GeometricPoint.finiteFiber xbar)) :
    (siteFiberBaseChangeIso f xbar).inv.app ((FiniteEtale.toEtale Y).obj V)
      ((GeometricPoint.fundamentalGroupMap f xbar g).hom.app V b) =
    g.hom.app ((finiteEtaleBaseChange f).obj V)
      ((siteFiberBaseChangeIso f xbar).inv.app ((FiniteEtale.toEtale Y).obj V) b) := by
  rw [siteFiberBaseChangeIso_inv_finite, siteFiberBaseChangeIso_inv_finite]
  let t := finiteFiberBaseChangeIso f xbar
  change (t.app V).inv ((t.app V).hom
      (g.hom.app ((finiteEtaleBaseChange f).obj V) ((t.app V).inv b))) = _
  exact congrArg (fun k ↦ k
    (g.hom.app ((finiteEtaleBaseChange f).obj V) ((t.app V).inv b))) (t.app V).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
/-- Geometric fiber base change induces an actual equivalence of neighborhood elements. -/
def baseChangeElementsEquivalence :
    ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).fiber).Elements ≌
      (smallEtalePullback f ⋙ (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber).Elements where
  functor := (siteFiberBaseChangeIso f xbar).inv.mapElements
  inverse := (siteFiberBaseChangeIso f xbar).hom.mapElements
  unitIso := NatIso.ofComponents
    (fun a ↦
      { hom := CategoryTheory.CategoryOfElements.homMk _ _ (𝟙 a.1) (by
          change ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
            (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).fiber.map (𝟙 a.1)) a.2 = _
          rw [CategoryTheory.Functor.map_id]
          exact (((siteFiberBaseChangeIso f xbar).app _).toEquiv.right_inv a.2).symm)
        inv := CategoryTheory.CategoryOfElements.homMk _ _ (𝟙 a.1) (by
          change ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
            (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).fiber.map (𝟙 a.1))
              ((siteFiberBaseChangeIso f xbar).hom.app _
                ((siteFiberBaseChangeIso f xbar).inv.app _ a.2)) = a.2
          rw [CategoryTheory.Functor.map_id]
          exact ((siteFiberBaseChangeIso f xbar).app _).toEquiv.right_inv a.2)
        hom_inv_id := by
          rcases a with ⟨V, a⟩
          apply Subtype.ext
          change (𝟙 V) ≫ (𝟙 V) = 𝟙 V
          simp
        inv_hom_id := by
          rcases a with ⟨V, a⟩
          apply Subtype.ext
          change (𝟙 V) ≫ (𝟙 V) = 𝟙 V
          simp })
    (by
      rintro ⟨V, a⟩ ⟨W, b⟩ ⟨h, hh⟩
      apply Subtype.ext
      change h ≫ 𝟙 W = 𝟙 V ≫ h
      simp)
  counitIso := NatIso.ofComponents
    (fun a ↦
      { hom := CategoryTheory.CategoryOfElements.homMk _ _ (𝟙 a.1) (by
          change ((smallEtalePullback f ⋙
            (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber).map (𝟙 a.1))
              ((siteFiberBaseChangeIso f xbar).inv.app _
                ((siteFiberBaseChangeIso f xbar).hom.app _ a.2)) = a.2
          rw [CategoryTheory.Functor.map_id]
          exact ((siteFiberBaseChangeIso f xbar).app _).toEquiv.left_inv a.2)
        inv := CategoryTheory.CategoryOfElements.homMk _ _ (𝟙 a.1) (by
          change ((smallEtalePullback f ⋙
            (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber).map (𝟙 a.1)) a.2 = _
          rw [CategoryTheory.Functor.map_id]
          exact (((siteFiberBaseChangeIso f xbar).app _).toEquiv.left_inv a.2).symm)
        hom_inv_id := by
          rcases a with ⟨V, a⟩
          apply Subtype.ext
          change (𝟙 V) ≫ (𝟙 V) = 𝟙 V
          simp
        inv_hom_id := by
          rcases a with ⟨V, a⟩
          apply Subtype.ext
          change (𝟙 V) ≫ (𝟙 V) = 𝟙 V
          simp })
    (by
      rintro ⟨V, a⟩ ⟨W, b⟩ ⟨h, hh⟩
      apply Subtype.ext
      change h ≫ 𝟙 W = 𝟙 V ≫ h
      simp)
  functor_unitIso_comp := by
    rintro ⟨V, a⟩
    apply Subtype.ext
    change (𝟙 V) ≫ (𝟙 V) = 𝟙 V
    simp

instance baseChangeFiber_initiallySmall :
    InitiallySmall.{u} (smallEtalePullback f ⋙ (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).fiber).Elements := by
  letI : InitiallySmall.{u}
      (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).fiber.Elements :=
    (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).initiallySmall
  exact initiallySmall_of_initial_of_initiallySmall
    (baseChangeElementsEquivalence f xbar).functor

variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ,
    (smallEtalePullback f).op.HasLeftKanExtension P]

/-- The specified sheaf pullback is left adjoint to continuous direct image. -/
instance baseChangePushforward_isRightAdjoint :
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
  (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} Λ)).isRightAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- The comapped module fiber is identified with the image-point fiber through
the actual natural transformation on geometric points. -/
def comapModuleFiberIso :
    ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites (smallEtalePullback f)).sheafFiber
      (A := ModuleCat.{u + 1} Λ) ≅ StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) where
  hom := CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber
    ⟨(siteFiberBaseChangeIso f xbar).hom⟩
  inv := CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber
    ⟨(siteFiberBaseChangeIso f xbar).inv⟩
  hom_inv_id := by
    let a : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
        (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)) ⟶
        ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites
          (smallEtalePullback f)) := ⟨(siteFiberBaseChangeIso f xbar).hom⟩
    let b : ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites
        (smallEtalePullback f)) ⟶ (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
          (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)) := ⟨(siteFiberBaseChangeIso f xbar).inv⟩
    have h : b ≫ a = 𝟙 _ := by
      apply CategoryTheory.GrothendieckTopology.Point.Hom.ext
      exact (siteFiberBaseChangeIso f xbar).hom_inv_id
    exact (CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_comp b a).symm.trans
      (by rw [h, CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_id])
  inv_hom_id := by
    let a : (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
        (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)) ⟶
        ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites
          (smallEtalePullback f)) := ⟨(siteFiberBaseChangeIso f xbar).hom⟩
    let b : ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites
        (smallEtalePullback f)) ⟶ (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint
          (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)) := ⟨(siteFiberBaseChangeIso f xbar).inv⟩
    have h : a ≫ b = 𝟙 _ := by
      apply CategoryTheory.GrothendieckTopology.Point.Hom.ext
      exact (siteFiberBaseChangeIso f xbar).inv_hom_id
    exact (CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_comp a b).symm.trans
      (by rw [h, CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber_id]; rfl)

/-- The module stalk/pullback comparison is the canonical site-point comap
comparison followed by the actual projection/lift map on geometric fibers. -/
def stalkBaseChangeIso :
    (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology ⋙ StalkRepresentation.stalk Λ xbar ≅
        StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) :=
  -- Local instance justification (search instability): fix the module-carrier universe for products in the site-point skyscraper adjunction; generic max-universe search is ambiguous.
  letI : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u, u + 1, u + 1}
  let e : ((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar).comapOfMorphismOfSites
      (smallEtalePullback f)).sheafFiber (A := ModuleCat.{u + 1} Λ) ≅
      (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology ⋙ StalkRepresentation.stalk Λ xbar :=
    @CategoryTheory.GrothendieckTopology.Point.sheafFiberComapIsoOfMorphismOfSites.{u, u + 1, u, u + 1, u, u + 1, u + 2}
      Y.Etale X.Etale _ _ Y.smallEtaleTopology X.smallEtaleTopology
      (AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint xbar) (smallEtalePullback f) _ _ (ModuleCat.{u + 1} Λ) _
      (inferInstance : HasProducts.{u} (ModuleCat.{u + 1} Λ))
      (baseChangePushforward_isRightAdjoint Λ f)
      (inferInstance : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ))
  e.symm ≪≫ comapModuleFiberIso Λ f xbar

section SitePoint

open CategoryTheory.GrothendieckTopology.Point

universe w v
variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (p : GrothendieckTopology.Point.{w} K) (F : C ⥤ D) [RepresentablyFlat F]
  (hF : CoverPreserving J K F) [InitiallySmall (F ⋙ p.fiber).Elements]
  (A : Type*) [Category.{v} A] [HasProducts.{w} A]
  [F.IsContinuous J K] [(F.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [HasColimitsOfSize.{w, w} A]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The skyscraper adjunction unit evaluates to the usual germ map. -/
@[reassoc] private theorem skyscraperUnit_germ (G : Sheaf K A) (U : D) (a : p.fiber.obj U) :
    (p.skyscraperSheafAdjunction.unit.app G).hom.app (op U) ≫ Pi.π _ a =
      p.toPresheafFiber U a G.obj := by
  rw [← Adjunction.homEquiv_id]
  erw [p.skyscraperSheafAdjunction_homEquiv_apply_hom,
    p.skyscraperPresheafHomEquiv_app_π, Category.comp_id]
  rfl
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The point-comap comparison sends a germ through the sheaf adjunction unit. -/
private theorem comapFiberIso_germ (G : Sheaf J A) (U : C) (a : p.fiber.obj (F.obj U)) :
    (p.comap F hF).toPresheafFiber U a G.obj ≫
      (p.sheafFiberComapIso F hF A).hom.app G =
    ((F.sheafAdjunctionContinuous A J K).unit.app G).hom.app (op U) ≫
      p.toPresheafFiber (F.obj U) a ((F.sheafPullback A J K).obj G).obj := by
  let q := p.comap F hF
  let adj := F.sheafAdjunctionContinuous A J K
  have h := unit_conjugateEquiv_symm (adj.comp p.skyscraperSheafAdjunction)
    q.skyscraperSheafAdjunction
    (p.skyscraperSheafFunctorCompSheafPushforwardContinuous F hF A).hom G
  have hh := congrArg (fun k ↦ k.hom.app (op U) ≫ Pi.π _ a) h
  simp only [Adjunction.comp_unit_app, skyscraperSheafFunctorCompSheafPushforwardContinuous,
    Iso.refl_hom, NatTrans.id_app] at hh
  erw [Category.comp_id] at hh
  change ((adj.unit.app G).hom.app (op U) ≫
      (p.skyscraperSheafAdjunction.unit.app _).hom.app (op (F.obj U))) ≫ Pi.π _ a =
    ((q.skyscraperSheafAdjunction.unit.app G).hom.app (op U) ≫
      (q.skyscraperPresheafFunctor.map ((p.sheafFiberComapIso F hF A).hom.app G)).app (op U)) ≫ Pi.π _ a at hh
  simp only [Category.assoc, skyscraperPresheafFunctor_map_app] at hh
  erw [Pi.map_π] at hh
  have hh' := hh.symm
  erw [← Category.assoc, skyscraperUnit_germ q A G U a] at hh'
  simpa only [skyscraperUnit_germ] using hh'

end SitePoint

omit [ConnectedSpace X] [ConnectedSpace Y] [Finite Λ]
  [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse stalk comparison pulls a local section and its geometric pointing back. -/
theorem stalkBaseChangeIso_inv_germ
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (V : Y.Etale) (b : (toSmallEtalePoint (GeometricPoint.map xbar f)).fiber.obj V) :
    (toSmallEtalePoint (GeometricPoint.map xbar f)).toPresheafFiber V b F.obj ≫
      (stalkBaseChangeIso Λ f xbar).inv.app F =
    ((smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} Λ)).unit.app F).hom.app (op V) ≫
      (toSmallEtalePoint xbar).toPresheafFiber ((smallEtalePullback f).obj V)
        ((siteFiberBaseChangeIso f xbar).inv.app V b)
        (((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj F).obj := by
  letI : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    ModuleCat.hasLimitsOfSize.{u, u, u + 1, u + 1}
  let p := toSmallEtalePoint xbar
  let q : Y.smallEtaleTopology.Point := p.comapOfMorphismOfSites (smallEtalePullback f)
  let e : q.sheafFiber (A := ModuleCat.{u + 1} Λ) ≅
      (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology ⋙ p.sheafFiber :=
    p.sheafFiberComapIsoOfMorphismOfSites (smallEtalePullback f) (ModuleCat.{u + 1} Λ)
  change (toSmallEtalePoint (GeometricPoint.map xbar f)).toPresheafFiber V b F.obj ≫
    ((comapModuleFiberIso Λ f xbar).inv.app F ≫ e.hom.app F) = _
  rw [← Category.assoc]
  change ((toSmallEtalePoint (GeometricPoint.map xbar f)).toPresheafFiber V b F.obj ≫
    (⟨(siteFiberBaseChangeIso f xbar).inv⟩ : q ⟶
      toSmallEtalePoint (GeometricPoint.map xbar f)).presheafFiber.app F.obj) ≫ e.hom.app F = _
  dsimp only [GrothendieckTopology.Point.Hom.presheafFiber]
  simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact comapFiberIso_germ p (smallEtalePullback f)
    (CoverPreserving.of_isContinuous _ _ _) (ModuleCat.{u + 1} Λ) F V _

variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical stalk base change intertwines monodromy for every finite locally constant module sheaf. -/
theorem stalkBaseChangeIso_equivariant
    (F : (Sheaf.finiteTypeLocallyConstantModule Y.smallEtaleTopology Λ).FullSubcategory)
    (g : Aut (GeometricPoint.finiteFiber xbar)) :
    StalkRepresentation.representation Λ xbar ((finiteTypeLocallyConstantModulePullback f Λ).obj F) g ≫
        (stalkBaseChangeIso Λ f xbar).hom.app F.obj =
      (stalkBaseChangeIso Λ f xbar).hom.app F.obj ≫
        StalkRepresentation.representation Λ (GeometricPoint.map xbar f) F (GeometricPoint.fundamentalGroupMap f xbar g) := by
  let P := (finiteTypeLocallyConstantModulePullback f Λ).obj F
  let e := (stalkBaseChangeIso Λ f xbar).app F.obj
  have hi : StalkRepresentation.representation Λ (GeometricPoint.map xbar f) F
        (GeometricPoint.fundamentalGroupMap f xbar g) ≫ e.inv =
      e.inv ≫ StalkRepresentation.representation Λ xbar P g := by
    letI := StalkRepresentation.germMap_isIso Λ (GeometricPoint.map xbar f) F
    apply (cancel_epi (StalkRepresentation.germMap Λ (GeometricPoint.map xbar f) F.obj)).mp
    apply colimit.hom_ext
    rintro ⟨⟨V, b⟩⟩
    simp only [← Category.assoc, StalkRepresentation.ι_germMap]
    erw [StalkRepresentation.germ_representation Λ (GeometricPoint.map xbar f) F
      (GeometricPoint.fundamentalGroupMap f xbar g) (op ⟨V, b⟩)]
    change _ ≫ (stalkBaseChangeIso Λ f xbar).inv.app F.obj =
      (_ ≫ (stalkBaseChangeIso Λ f xbar).inv.app F.obj) ≫ _
    rw [stalkBaseChangeIso_inv_germ, stalkBaseChangeIso_inv_germ, Category.assoc]
    erw [StalkRepresentation.germ_representation Λ xbar P g
      (op ⟨(finiteEtaleBaseChange f).obj V,
        (siteFiberBaseChangeIso f xbar).inv.app ((FiniteEtale.toEtale Y).obj V) b⟩)]
    erw [siteFiberBaseChangeIso_inv_equivariant f xbar V b g]
    rfl
  change StalkRepresentation.representation Λ xbar P g ≫ e.hom =
    e.hom ≫ StalkRepresentation.representation Λ (GeometricPoint.map xbar f) F
      (GeometricPoint.fundamentalGroupMap f xbar g)
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, ← hi, Category.assoc, e.inv_hom_id,
    Category.comp_id, e.inv_hom_id_assoc]

/-- Pull the published finite associated sheaf back as a finite locally constant module sheaf. -/
def finitePulledSheaf
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :=
  (finiteTypeLocallyConstantModulePullback f Λ).obj
    ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ
      (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).inverse.obj M)

/-- Restrict a finite representation along the geometric fundamental-group map. -/
def finiteRestricted
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :
    (finiteTypeDiscreteModule Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))).FullSubcategory :=
  ⟨(discreteModuleRes (GeometricPoint.fundamentalGroupMap f xbar)).obj M.obj, M.property⟩

/-- The finite pullback stalk is mapped to the restricted coefficient by the
actual site-point base-change comparison and published germ counit. -/
def finitePullbackStalkIso
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :
    (StalkRepresentation.stalk Λ xbar).obj (finitePulledSheaf Λ f xbar M).obj ≅
      (finiteRestricted Λ f xbar M).obj.obj.V :=
  (stalkBaseChangeIso Λ f xbar).app ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).obj M) ≪≫
    (ModuleSheafInverse.counitLinearEquiv (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) Λ M).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Geometric base change intertwines monodromy through the actual projection/lift fiber map. -/
theorem finitePullbackStalkIso_equivariant
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory)
    (g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) :
    ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj
        (finitePulledSheaf Λ f xbar M)).obj.obj.ρ g ≫ (finitePullbackStalkIso Λ f xbar M).hom =
      (finitePullbackStalkIso Λ f xbar M).hom ≫ (finiteRestricted Λ f xbar M).obj.obj.ρ g := by
  let F := (finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ
    (GeometricPoint.map xbar f)).inverse.obj M
  change StalkRepresentation.representation Λ xbar
      ((finiteTypeLocallyConstantModulePullback f Λ).obj F) g ≫
        ((stalkBaseChangeIso Λ f xbar).hom.app F.obj ≫
          (ModuleSheafInverse.counitLinearEquiv (GeometricPoint.map xbar f) Λ M).toModuleIso.hom) =
    ((stalkBaseChangeIso Λ f xbar).hom.app F.obj ≫
      (ModuleSheafInverse.counitLinearEquiv (GeometricPoint.map xbar f) Λ M).toModuleIso.hom) ≫
        M.obj.obj.ρ (GeometricPoint.fundamentalGroupMap f xbar g)
  have hc := ModuleSheafInverse.counit_equivariant (GeometricPoint.map xbar f) Λ M
    (GeometricPoint.fundamentalGroupMap f xbar g)
  change StalkRepresentation.representation Λ (GeometricPoint.map xbar f) F
      (GeometricPoint.fundamentalGroupMap f xbar g) ≫
        (ModuleSheafInverse.counitLinearEquiv (GeometricPoint.map xbar f) Λ M).toModuleIso.hom =
    (ModuleSheafInverse.counitLinearEquiv (GeometricPoint.map xbar f) Λ M).toModuleIso.hom ≫
      M.obj.obj.ρ (GeometricPoint.fundamentalGroupMap f xbar g) at hc
  rw [← Category.assoc, stalkBaseChangeIso_equivariant, Category.assoc, hc, ← Category.assoc]

/-- The finite representation comparison upgrades the specified linear stalk map equivariantly. -/
def finitePullbackRepIso
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :
    (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj
        (finitePulledSheaf Λ f xbar M) ≅ finiteRestricted Λ f xbar M :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (Action.mkIso (finitePullbackStalkIso Λ f xbar M) (finitePullbackStalkIso_equivariant Λ f xbar M)))

/-- The finite associated-sheaf base-change map uses the published sheaf unit and
inverse functor applied to the specified equivariant stalk comparison. -/
def finiteBaseChangeIso
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj
      ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).obj M) ≅
        (associatedSheafFunctor Λ xbar).obj (finiteRestricted Λ f xbar M) :=
  (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).ι.mapIso
    ((finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar).unitIso.app
        (finitePulledSheaf Λ f xbar M) ≪≫
      (finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar).inverse.mapIso
        (finitePullbackRepIso Λ f xbar M))

set_option backward.isDefEq.respectTransparency false in
/-- The finite sheaf comparison induces its prescribed linear stalk comparison. -/
theorem finiteBaseChangeIso_stalk
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))).FullSubcategory) :
    (StalkRepresentation.stalk Λ xbar).map (finiteBaseChangeIso Λ f xbar M).hom ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteRestricted Λ f xbar M)).toModuleIso.hom =
      (finitePullbackStalkIso Λ f xbar M).hom := by
  let E := finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar
  let A := finitePulledSheaf Λ f xbar M
  let h : E.functor.obj A ⟶ finiteRestricted Λ f xbar M :=
    (finitePullbackRepIso Λ f xbar M).hom
  have hn : E.functor.map (E.inverse.map h) ≫
      E.counitIso.hom.app (finiteRestricted Λ f xbar M) =
      E.counitIso.hom.app (E.functor.obj A) ≫ h := E.counitIso.hom.naturality h
  have hh : E.functor.map (E.unitIso.hom.app A ≫ E.inverse.map h) ≫
      E.counitIso.hom.app (finiteRestricted Λ f xbar M) = h := by
    rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
    exact (congrArg (fun k ↦ k ≫ h) (E.functor_unitIso_comp A)).trans (Category.id_comp h)
  exact congrArg (fun k ↦ k.hom.hom.hom) hh

/-- Restriction of all discrete representations along the actual induced map. -/
def restriction : DiscreteModuleCat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f))) ⥤
    DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)) :=
  discreteModuleRes (GeometricPoint.fundamentalGroupMap f xbar)

/-- Restriction retains the same finite submodule and restricts its stability proof. -/
def restrictedIndex
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
    FiniteSubrepresentation Λ xbar ((restriction Λ f xbar).obj M) :=
  ⟨S.val, ⟨fun g m hm ↦ S.property.1 (GeometricPoint.fundamentalGroupMap f xbar g) m hm, S.property.2⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two finite restrictions agree through the identity linear map on the submodule. -/
def restrictedIndexIso
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
    finiteRestricted Λ f xbar (finiteObject S) ≅ finiteObject (restrictedIndex Λ f xbar S) :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ ↦ by ext m; rfl)))

/-- A finite arithmetic stage pulls back to its actual restricted geometric stage. -/
def baseChangeStageIso
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :=
  finiteBaseChangeIso Λ f xbar (finiteObject S) ≪≫
    (associatedSheafFunctor Λ xbar).mapIso (restrictedIndexIso Λ f xbar S)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the finite index does not alter the linear finite-stage comparison. -/
theorem baseChangeStageIso_stalk
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
    (StalkRepresentation.stalk Λ xbar).map (baseChangeStageIso Λ f xbar S).hom ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (restrictedIndex Λ f xbar S))).toModuleIso.hom =
      (finitePullbackStalkIso Λ f xbar (finiteObject S)).hom := by
  let E := finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar
  have hn := congrArg (fun k ↦ k.hom.hom.hom)
    (E.counit_naturality (restrictedIndexIso Λ f xbar S).hom)
  change (StalkRepresentation.stalk Λ xbar).map
      ((associatedSheafFunctor Λ xbar).map (restrictedIndexIso Λ f xbar S).hom) ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (restrictedIndex Λ f xbar S))).toModuleIso.hom =
      (ModuleSheafInverse.counitLinearEquiv xbar Λ
        (finiteRestricted Λ f xbar (finiteObject S))).toModuleIso.hom ≫ 𝟙 _ at hn
  simp only [Category.comp_id] at hn
  change (StalkRepresentation.stalk Λ xbar).map
      ((finiteBaseChangeIso Λ f xbar (finiteObject S)).hom ≫
        (associatedSheafFunctor Λ xbar).map (restrictedIndexIso Λ f xbar S).hom) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, hn, finiteBaseChangeIso_stalk]

set_option backward.isDefEq.respectTransparency false in
/-- Finite-stage comparisons commute with coefficient maps sharing their linear map. -/
theorem baseChangeStageIso_naturality_of_hom
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    {S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M}
    {T : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) N}
    (a : finiteObject S ⟶ finiteObject T)
    (b : finiteObject (restrictedIndex Λ f xbar S) ⟶ finiteObject (restrictedIndex Λ f xbar T))
    (hab : a.hom.hom.hom = b.hom.hom.hom) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).map
        ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map a) ≫
        (baseChangeStageIso Λ f xbar T).hom =
      (baseChangeStageIso Λ f xbar S).hom ≫
        (associatedSheafFunctor Λ xbar).map
          b := by
  let F := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let E := finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ xbar
  let EY := finiteTypeLocallyConstantModule_equivalence_finitePi1LambdaModules Λ
    (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)
  suffices hh :
      (ObjectProperty.homMk (F.map ((associatedSheafFunctor Λ
          (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map a) ≫
          (baseChangeStageIso Λ f xbar T).hom) :
        finitePulledSheaf Λ f xbar (finiteObject S) ⟶
          E.inverse.obj (finiteObject (restrictedIndex Λ f xbar T))) =
      ObjectProperty.homMk ((baseChangeStageIso Λ f xbar S).hom ≫
        (associatedSheafFunctor Λ xbar).map b) from
    congrArg (fun k ↦ k.hom) hh
  apply E.functor.map_injective
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change (StalkRepresentation.stalk Λ xbar).map (_ ≫ _) =
    (StalkRepresentation.stalk Λ xbar).map (_ ≫ _)
  apply (cancel_mono (ModuleSheafInverse.counitLinearEquiv xbar Λ
    (finiteObject (restrictedIndex Λ f xbar T))).toModuleIso.hom).mp
  have hc := congrArg (fun k ↦ k.hom.hom.hom) (EY.counit_naturality a)
  have hr := congrArg (fun k ↦ k.hom.hom.hom) (E.counit_naturality b)
  change (StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
      ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map a) ≫
        (ModuleSheafInverse.counitLinearEquiv (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)
          Λ (finiteObject T)).toModuleIso.hom =
      (ModuleSheafInverse.counitLinearEquiv (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)
        Λ (finiteObject S)).toModuleIso.hom ≫ a.hom.hom.hom at hc
  change (StalkRepresentation.stalk Λ xbar).map
      ((associatedSheafFunctor Λ xbar).map b) ≫
        (ModuleSheafInverse.counitLinearEquiv xbar Λ
          (finiteObject (restrictedIndex Λ f xbar T))).toModuleIso.hom =
      (ModuleSheafInverse.counitLinearEquiv xbar Λ
        (finiteObject (restrictedIndex Λ f xbar S))).toModuleIso.hom ≫
          b.hom.hom.hom at hr
  rw [Functor.map_comp, Category.assoc, baseChangeStageIso_stalk,
    Functor.map_comp, Category.assoc, hr, ← Category.assoc, baseChangeStageIso_stalk]
  change (StalkRepresentation.stalk Λ xbar).map (F.map _) ≫
      ((stalkBaseChangeIso Λ f xbar).hom.app _ ≫ _) =
    ((stalkBaseChangeIso Λ f xbar).hom.app _ ≫ _) ≫ _
  have hn := (stalkBaseChangeIso Λ f xbar).hom.naturality
    ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map a)
  change (StalkRepresentation.stalk Λ xbar).map (F.map _) ≫
      (stalkBaseChangeIso Λ f xbar).hom.app _ =
    (stalkBaseChangeIso Λ f xbar).hom.app _ ≫
      (StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map _ at hn
  rw [← Category.assoc, hn, Category.assoc, hc, ← Category.assoc, hab]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified finite-stage comparisons commute with inclusions. -/
theorem baseChangeStageIso_naturality
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    {S T : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M}
    (h : S ≤ T) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).map
        ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map (finiteInclusion h)) ≫
        (baseChangeStageIso Λ f xbar T).hom =
      (baseChangeStageIso Λ f xbar S).hom ≫
        (associatedSheafFunctor Λ xbar).map
          (finiteInclusion (show restrictedIndex Λ f xbar S ≤ restrictedIndex Λ f xbar T from h)) := by
  exact baseChangeStageIso_naturality_of_hom Λ f xbar
    (finiteInclusion h)
    (finiteInclusion (show restrictedIndex Λ f xbar S ≤ restrictedIndex Λ f xbar T from h)) rfl

/-- Pullback preserves the realization colimit through its existing geometric adjunction. -/
instance baseChangePullback_isLeftAdjoint :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).IsLeftAdjoint :=
  (smallEtalePullback_sheafAdjunction f (ModuleCat.{u + 1} Λ)).isLeftAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- The finite-stage base-change maps followed by the geometric colimit inclusions. -/
def baseChangeCocone
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    Cocone (diagram M ⋙ (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology) where
  pt := obj ((restriction Λ f xbar).obj M)
  ι := { app := fun S ↦ (baseChangeStageIso Λ f xbar S).hom ≫
           colimit.ι (diagram ((restriction Λ f xbar).obj M)) (restrictedIndex Λ f xbar S)
         naturality := by
           intro S T h
           change ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
             Y.smallEtaleTopology X.smallEtaleTopology).map
               ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
                 (finiteInclusion h.le)) ≫ ((baseChangeStageIso Λ f xbar T).hom ≫ _) =
             ((baseChangeStageIso Λ f xbar S).hom ≫ _) ≫ 𝟙 _
           rw [Category.comp_id, ← Category.assoc, baseChangeStageIso_naturality, Category.assoc]
           exact congrArg (fun k ↦ (baseChangeStageIso Λ f xbar S).hom ≫ k)
             (colimit.w (diagram ((restriction Λ f xbar).obj M))
               (homOfLE (show restrictedIndex Λ f xbar S ≤ restrictedIndex Λ f xbar T from h.le))) }

/-- The ambient associated-sheaf base-change map is the colimit of the specified finite maps. -/
def baseChangeMap
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj (obj M) ⟶
      obj ((restriction Λ f xbar).obj M) :=
  (preservesColimitIso ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology) (diagram M)).hom ≫
      colimit.desc _ (baseChangeCocone Λ f xbar M)

set_option backward.isDefEq.respectTransparency false in
/-- On each arithmetic stage the colimit comparison is its specified finite comparison. -/
theorem ι_baseChangeMap
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f))))
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).map (colimit.ι (diagram M) S) ≫
        baseChangeMap Λ f xbar M =
      (baseChangeStageIso Λ f xbar S).hom ≫
        colimit.ι (diagram ((restriction Λ f xbar).obj M)) (restrictedIndex Λ f xbar S) := by
  unfold baseChangeMap
  rw [← Category.assoc, ι_preservesColimitIso_hom, colimit.ι_desc]
  rfl

/-- The arithmetic orbit span of a finite geometric subrepresentation. -/
def arithmeticSpan
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ xbar ((restriction Λ f xbar).obj M)) :
    Submodule Λ M.obj.V :=
  Submodule.span Λ {m | ∃ (g : Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))
    (n : M.obj.V), n ∈ S.val ∧ (M.obj.ρ g).hom n = m}

omit [Finite Λ]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ, (smallEtalePullback f).op.HasLeftKanExtension P]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
  [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- Compactness and discrete continuity make the arithmetic orbit span finite and invariant. -/
theorem arithmeticSpan_properties
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ xbar ((restriction Λ f xbar).obj M)) :
    (∀ g, ∀ m ∈ arithmeticSpan Λ f xbar S, (M.obj.ρ g).hom m ∈ arithmeticSpan Λ f xbar S) ∧
      Module.Finite Λ (arithmeticSpan Λ f xbar S) := by
  classical
  let G := Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber
    (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f))
  have hstable : ∀ g : G, arithmeticSpan Λ f xbar S ≤
      (arithmeticSpan Λ f xbar S).comap (M.obj.ρ g).hom := by
    intro g
    apply Submodule.span_le.mpr
    rintro _ ⟨h, n, hn, rfl⟩
    apply Submodule.subset_span
    exact ⟨g * h, n, hn, congrArg (fun k ↦ k.hom n) (M.obj.ρ.map_mul g h)⟩
  refine ⟨fun g m hm ↦ hstable g hm, ?_⟩
  have hfg : (S.val : Submodule Λ M.obj.V).FG := Module.Finite.iff_fg.mp S.property.2
  obtain ⟨t, ht⟩ := hfg
  have horbit (n : M.obj.V) : (MulAction.orbit G n).Finite := by
    letI : Finite (G ⧸ MulAction.stabilizer G n) :=
      Subgroup.quotient_finite_of_isOpen _ (M.property n)
    letI : Finite (MulAction.orbit G n) :=
      Finite.of_equiv (G ⧸ MulAction.stabilizer G n)
        (MulAction.orbitEquivQuotientStabilizer G n).symm
    exact Set.toFinite _
  let t₀ : Finset M.obj.V := t
  have ht₀ : Submodule.span Λ (t₀ : Set M.obj.V) = S.val := ht
  let T : Set M.obj.V := ⋃ n ∈ (t₀ : Set M.obj.V), MulAction.orbit G n
  have hT : T.Finite := t₀.finite_toSet.biUnion (fun n _ ↦ horbit n)
  let Q : Submodule Λ M.obj.V := Submodule.span Λ T
  have hQ : ∀ g : G, Q ≤ Q.comap (M.obj.ρ g).hom := by
    intro g
    apply Submodule.span_le.mpr
    intro m hm
    obtain ⟨n, hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨hn, hm⟩ := Set.mem_iUnion.mp hm
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr
      ⟨hn, MulAction.mem_orbit_of_mem_orbit g hm⟩⟩
  have hS : S.val ≤ Q := by
    rw [← ht₀]
    apply Submodule.span_le.mpr
    intro n hn
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, MulAction.mem_orbit_self n⟩⟩
  have heq : arithmeticSpan Λ f xbar S = Q := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨g, n, hn, rfl⟩
      exact hQ g (hS hn)
    · apply Submodule.span_le.mpr
      intro m hm
      obtain ⟨n, hm⟩ := Set.mem_iUnion.mp hm
      obtain ⟨hn, hm⟩ := Set.mem_iUnion.mp hm
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hm
      apply Submodule.subset_span
      exact ⟨g, n, ht₀ ▸ Submodule.subset_span hn, rfl⟩
  rw [heq]
  exact Module.Finite.span_of_finite Λ hT

/-- The actual finite arithmetic stage containing a given finite geometric stage. -/
def arithmeticStage
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ xbar ((restriction Λ f xbar).obj M)) :
    FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M :=
  ⟨arithmeticSpan Λ f xbar S, arithmeticSpan_properties Λ f xbar S⟩

omit [Finite Λ]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ, (smallEtalePullback f).op.HasLeftKanExtension P]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
  [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- Each geometric stage includes in the restriction of its arithmetic orbit span. -/
theorem le_restrictedArithmeticStage
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ xbar ((restriction Λ f xbar).obj M)) :
    S ≤ restrictedIndex Λ f xbar (arithmeticStage Λ f xbar S) := by
  intro m hm
  change m ∈ arithmeticSpan Λ f xbar S
  apply Submodule.subset_span
  refine ⟨1, m, hm, ?_⟩
  have h := M.obj.ρ.map_one
  exact congrArg (fun k ↦ k.hom m) h

omit [Finite Λ]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ, (smallEtalePullback f).op.HasLeftKanExtension P]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
  [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- Spanning the arithmetic orbit of an already invariant arithmetic stage recovers that stage. -/
theorem arithmeticStage_restrictedIndex
    {M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
    arithmeticStage Λ f xbar (restrictedIndex Λ f xbar S) = S := by
  apply Subtype.ext
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g, n, hn, rfl⟩
    exact S.property.1 g n hn
  · exact le_restrictedArithmeticStage Λ f xbar (restrictedIndex Λ f xbar S)

set_option backward.isDefEq.respectTransparency false in
/-- Reverse base change is specified on each finite geometric stage. -/
def baseChangeInverseCocone
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    Cocone (diagram ((restriction Λ f xbar).obj M)) where
  pt := ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj (obj M)
  ι :=
    { app := fun S ↦
        (associatedSheafFunctor Λ xbar).map
          (finiteInclusion (le_restrictedArithmeticStage Λ f xbar S)) ≫
        (baseChangeStageIso Λ f xbar (arithmeticStage Λ f xbar S)).inv ≫
        ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).map
          (colimit.ι (diagram M) (arithmeticStage Λ f xbar S))
      naturality := by
        intro S T h
        let F := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology
        let A := arithmeticStage Λ f xbar S
        let B := arithmeticStage Λ f xbar T
        have hA : A ≤ B := by
          apply Submodule.span_mono
          rintro m ⟨g, n, hn, e⟩
          exact ⟨g, n, h.le hn, e⟩
        let hR : restrictedIndex Λ f xbar A ≤ restrictedIndex Λ f xbar B := hA
        let hS := le_restrictedArithmeticStage Λ f xbar S
        let hT := le_restrictedArithmeticStage Λ f xbar T
        have hh : finiteInclusion h.le ≫ finiteInclusion hT =
            finiteInclusion hS ≫ finiteInclusion hR := by
          ext m
          rfl
        have hi : (baseChangeStageIso Λ f xbar A).inv ≫
            F.map ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
              (finiteInclusion hA)) =
            (associatedSheafFunctor Λ xbar).map (finiteInclusion hR) ≫
              (baseChangeStageIso Λ f xbar B).inv := by
          apply (cancel_epi (baseChangeStageIso Λ f xbar A).hom).mp
          rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← baseChangeStageIso_naturality,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have hw : F.map (colimit.ι (diagram M) A) =
            F.map ((associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
              (finiteInclusion hA)) ≫ F.map (colimit.ι (diagram M) B) := by
          rw [← F.map_comp]
          exact congrArg F.map (colimit.w (diagram M) (homOfLE hA)).symm
        change (associatedSheafFunctor Λ xbar).map (finiteInclusion h.le) ≫
            ((associatedSheafFunctor Λ xbar).map (finiteInclusion hT) ≫
              (baseChangeStageIso Λ f xbar B).inv ≫ F.map (colimit.ι (diagram M) B)) =
          ((associatedSheafFunctor Λ xbar).map (finiteInclusion hS) ≫
            (baseChangeStageIso Λ f xbar A).inv ≫ F.map (colimit.ι (diagram M) A)) ≫ 𝟙 _
        rw [Category.comp_id, hw]
        calc
          _ = (associatedSheafFunctor Λ xbar).map
              (finiteInclusion h.le ≫ finiteInclusion hT) ≫
                (baseChangeStageIso Λ f xbar B).inv ≫ F.map (colimit.ι (diagram M) B) := by
            rw [Functor.map_comp, Category.assoc]
          _ = (associatedSheafFunctor Λ xbar).map
              (finiteInclusion hS ≫ finiteInclusion hR) ≫
                (baseChangeStageIso Λ f xbar B).inv ≫ F.map (colimit.ι (diagram M) B) := by rw [hh]
          _ = _ := by
            rw [Functor.map_comp]
            simpa only [Category.assoc] using congrArg
              (fun k ↦ (associatedSheafFunctor Λ xbar).map (finiteInclusion hS) ≫
                k ≫ F.map (colimit.ι (diagram M) B)) hi.symm }

/-- The inverse comparison descends the explicit finite arithmetic-span maps. -/
def baseChangeInverse
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :=
  colimit.desc _ (baseChangeInverseCocone Λ f xbar M)

set_option backward.isDefEq.respectTransparency false in
/-- Base change and representation restriction agree through explicit maps in both directions. -/
def baseChangeIso
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj (obj M) ≅
      obj ((restriction Λ f xbar).obj M) where
  hom := baseChangeMap Λ f xbar M
  inv := baseChangeInverse Λ f xbar M
  hom_inv_id := by
    let F := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology
    apply (isColimitOfPreserves F (colimit.isColimit (diagram M))).hom_ext
    intro S
    change F.map (colimit.ι (diagram M) S) ≫
        (baseChangeMap Λ f xbar M ≫ baseChangeInverse Λ f xbar M) =
      F.map (colimit.ι (diagram M) S) ≫ 𝟙 _
    rw [← Category.assoc, ι_baseChangeMap, Category.assoc]
    unfold baseChangeInverse
    rw [colimit.ι_desc]
    change (baseChangeStageIso Λ f xbar S).hom ≫
        ((associatedSheafFunctor Λ xbar).map
            (finiteInclusion (le_restrictedArithmeticStage Λ f xbar (restrictedIndex Λ f xbar S))) ≫
          (baseChangeStageIso Λ f xbar
            (arithmeticStage Λ f xbar (restrictedIndex Λ f xbar S))).inv ≫
          F.map (colimit.ι (diagram M)
            (arithmeticStage Λ f xbar (restrictedIndex Λ f xbar S)))) = _
    have cancel : ∀ (T : FiniteSubrepresentation Λ
        (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M)
        (h : restrictedIndex Λ f xbar S ≤ restrictedIndex Λ f xbar T), T = S →
        (baseChangeStageIso Λ f xbar S).hom ≫
          ((associatedSheafFunctor Λ xbar).map (finiteInclusion h) ≫
            (baseChangeStageIso Λ f xbar T).inv ≫ F.map (colimit.ι (diagram M) T)) =
          F.map (colimit.ι (diagram M) S) ≫ 𝟙 _ := by
      intro T h hT
      subst T
      have hid : finiteInclusion h = 𝟙 _ := by
        ext m
        rfl
      simp only [hid, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id_assoc, Category.comp_id]
    exact cancel _ (le_restrictedArithmeticStage Λ f xbar (restrictedIndex Λ f xbar S))
      (arithmeticStage_restrictedIndex Λ f xbar S)
  inv_hom_id := by
    apply colimit.hom_ext
    intro S
    unfold baseChangeInverse
    rw [colimit.ι_desc_assoc]
    change (associatedSheafFunctor Λ xbar).map
        (finiteInclusion (le_restrictedArithmeticStage Λ f xbar S)) ≫
      (baseChangeStageIso Λ f xbar (arithmeticStage Λ f xbar S)).inv ≫
      (((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).map
        (colimit.ι (diagram M) (arithmeticStage Λ f xbar S)) ≫ baseChangeMap Λ f xbar M) = _
    rw [ι_baseChangeMap, Iso.inv_hom_id_assoc]
    exact (colimit.w (diagram ((restriction Λ f xbar).obj M))
      (homOfLE (le_restrictedArithmeticStage Λ f xbar S))).trans (Category.comp_id _).symm

/-- The explicit base-change comparison is an isomorphism. -/
instance baseChangeMap_isIso
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    IsIso (baseChangeMap Λ f xbar M) :=
  (baseChangeIso Λ f xbar M).isIso_hom

set_option backward.isDefEq.respectTransparency false in
/-- The associated-sheaf base-change map retains precisely the canonical stalk comparison. -/
theorem baseChangeMap_stalk
    (M : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))) :
    (StalkRepresentation.stalk Λ xbar).map (baseChangeMap Λ f xbar M) ≫
        stalkComparison ((restriction Λ f xbar).obj M) =
      (stalkBaseChangeIso Λ f xbar).hom.app (obj M) ≫ stalkComparison M := by
  let F := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let T := StalkRepresentation.stalk Λ xbar
  have stage (N : DiscreteModuleCat Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar)))
      (S : FiniteSubrepresentation Λ xbar N) :
      T.map (colimit.ι (diagram N) S) ≫ stalkComparison N =
        (ModuleSheafInverse.counitLinearEquiv xbar Λ (finiteObject S)).toModuleIso.hom ≫
          ModuleCat.ofHom S.val.subtype := by
    unfold stalkComparison
    rw [← Category.assoc, ι_preservesColimitIso_hom, colimit.ι_desc]
    rfl
  have stageY (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
      (StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
          (colimit.ι (diagram M) S) ≫ stalkComparison M =
        (ModuleSheafInverse.counitLinearEquiv (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)
          Λ (finiteObject S)).toModuleIso.hom ≫ ModuleCat.ofHom S.val.subtype := by
    unfold stalkComparison
    rw [← Category.assoc, ι_preservesColimitIso_hom, colimit.ι_desc]
    rfl
  letI : PreservesColimit (diagram M) (F ⋙ T) :=
    preservesColimit_of_natIso (diagram M) (stalkBaseChangeIso Λ f xbar).symm
  apply (isColimitOfPreserves (F ⋙ T) (colimit.isColimit (diagram M))).hom_ext
  intro S
  change T.map (F.map (colimit.ι (diagram M) S)) ≫ _ =
    T.map (F.map (colimit.ι (diagram M) S)) ≫ _
  rw [← T.map_comp_assoc, ι_baseChangeMap, T.map_comp, Category.assoc, stage,
    ← Category.assoc, baseChangeStageIso_stalk]
  have hn := (stalkBaseChangeIso Λ f xbar).hom.naturality (colimit.ι (diagram M) S)
  change T.map (F.map (colimit.ι (diagram M) S)) ≫
      (stalkBaseChangeIso Λ f xbar).hom.app (obj M) =
    (stalkBaseChangeIso Λ f xbar).hom.app ((diagram M).obj S) ≫
      (StalkRepresentation.stalk Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
        (colimit.ι (diagram M) S) at hn
  rw [← Category.assoc, hn, Category.assoc, stageY]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a finite stage, realization of a coefficient map is its actual image-stage map. -/
theorem ι_functor_map
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber xbar))}
    (a : M ⟶ N) (S : FiniteSubrepresentation Λ xbar M) :
    colimit.ι (diagram M) S ≫ functor.map a =
      (associatedSheafFunctor Λ xbar).map (toImage a S) ≫
        colimit.ι (diagram N) (image a S) := by
  change colimit.ι (diagram M) S ≫ colimit.desc _ (mapCocone a) = _
  rw [colimit.ι_desc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The geometric colimit comparison is natural in all arithmetic coefficient maps. -/
theorem baseChangeMap_naturality
    {M N : DiscreteModuleCat Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)))}
    (a : M ⟶ N) :
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).map (functor.map a) ≫ baseChangeMap Λ f xbar N =
      baseChangeMap Λ f xbar M ≫ functor.map ((restriction Λ f xbar).map a) := by
  let F := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  have stageY (S : FiniteSubrepresentation Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) M) :
      colimit.ι (diagram M) S ≫ functor.map a =
        (associatedSheafFunctor Λ (AlgebraicGeometry.Scheme.GeometricPoint.map xbar f)).map
          (toImage a S) ≫ colimit.ι (diagram N) (image a S) := by
    change colimit.ι (diagram M) S ≫ colimit.desc _ (mapCocone a) = _
    rw [colimit.ι_desc]
    rfl
  apply (isColimitOfPreserves F (colimit.isColimit (diagram M))).hom_ext
  intro S
  change F.map (colimit.ι (diagram M) S) ≫ (F.map (functor.map a) ≫ _) =
    F.map (colimit.ι (diagram M) S) ≫ (_ ≫ functor.map ((restriction Λ f xbar).map a))
  rw [← F.map_comp_assoc, stageY, F.map_comp, Category.assoc, ι_baseChangeMap]
  conv_rhs => rw [← Category.assoc, ι_baseChangeMap, Category.assoc, ι_functor_map]
  have hn := baseChangeStageIso_naturality_of_hom Λ f xbar
    (toImage a S) (toImage ((restriction Λ f xbar).map a) (restrictedIndex Λ f xbar S)) rfl
  have hh := congrArg
    (fun k ↦ k ≫ colimit.ι (diagram ((restriction Λ f xbar).obj N))
      (restrictedIndex Λ f xbar (image a S))) hn
  simp only [Category.assoc] at hh
  exact hh

/-- The natural geometric base-change comparison has the explicitly constructed components. -/
def baseChangeNatIso :
    functor (Λ := Λ) (xbar := AlgebraicGeometry.Scheme.GeometricPoint.map xbar f) ⋙
        (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology ≅
      restriction Λ f xbar ⋙ functor (Λ := Λ) (xbar := xbar) :=
  NatIso.ofComponents (baseChangeIso Λ f xbar) (fun a ↦ baseChangeMap_naturality Λ f xbar a)

end AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
