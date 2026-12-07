module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of associated module sheaves

The stalk comparison is the adjoint transpose of the composite from a module into the global
sections of its associated sheaf and then to the stalk. Its invertibility is packaged as a natural
isomorphism in the input module.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry ChangeOfRings

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

/-- Extend an `R`-module to the local ring at `x` through the map from global scalars. -/
@[stacks 01BH "extension of scalars to an associated-sheaf stalk"]
noncomputable abbrev stalkExtensionFunctor
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  ModuleCat.extendScalars (X.globalSectionsToStalk alpha x)

/-- Form an associated module sheaf and then take its stalk at `x`. -/
@[stacks 01BH "associated-sheaf stalk functor"]
noncomputable abbrev stalkFunctor
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  functor alpha ⋙ X.stalkModuleFunctor x

/-- The stalk-ring map of the point morphism classified by `alpha`. -/
@[stacks 01BH "point-map stalk ring map"]
noncomputable abbrev pointStalkMap
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    (RingedPoint.of R).presheaf.stalk RingedPoint.point →+* X.presheaf.stalk x :=
  ((pointMap alpha).hom.stalkMap x).hom

/-- The point-map stalk ring map factors the global-scalar map into the local ring. -/
@[stacks 01BH "point-map stalk factorization"]
theorem pointStalkMap_comp
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    (pointStalkMap alpha x).comp (RingedPoint.stalkIso R).inv.hom =
      X.globalSectionsToStalk alpha x := by
  classical
  ext r
  have hring : (RingedPoint.of R).presheaf.Γgerm RingedPoint.point
      ((RingedPoint.topCommRingIso R).inv r) =
      (RingedPoint.stalkIso R).inv r := by
    apply (ConcreteCategory.bijective_of_isIso (RingedPoint.stalkIso R).hom).injective
    change ((RingedPoint.of R).presheaf.Γgerm RingedPoint.point ≫
      (RingedPoint.stalkIso R).hom) ((RingedPoint.topCommRingIso R).inv r) =
      ((RingedPoint.stalkIso R).inv ≫ (RingedPoint.stalkIso R).hom) r
    rw [Iso.inv_hom_id]
    have hg : (RingedPoint.of R).presheaf.Γgerm RingedPoint.point ≫
        (RingedPoint.stalkIso R).hom = (RingedPoint.topCommRingIso R).hom := by
      change (skyscraperPresheaf RingedPoint.point
          (CommRingCat.of R)).germ ⊤ RingedPoint.point trivial ≫
        (skyscraperPresheafStalkOfSpecializes
          RingedPoint.point (CommRingCat.of R) (specializes_rfl : RingedPoint.point ⤳ RingedPoint.point)).hom = _
      rw [germ_skyscraperPresheafStalkOfSpecializes_hom]
      rfl
    rw [hg]
    change ((RingedPoint.topCommRingIso R).inv ≫
      (RingedPoint.topCommRingIso R).hom) r = r
    rw [Iso.inv_hom_id]
    rfl
  have h := PresheafedSpace.stalkMap_germ (pointMap alpha).hom ⊤ x trivial
  have h' := congrArg (fun q => q ((RingedPoint.topCommRingIso R).inv r)) h
  change ((RingedPoint.of R).presheaf.Γgerm RingedPoint.point ≫
      (pointMap alpha).hom.stalkMap x) ((RingedPoint.topCommRingIso R).inv r) = _ at h'
  change ((pointMap alpha).hom.stalkMap x).hom
      ((RingedPoint.of R).presheaf.Γgerm RingedPoint.point
        ((RingedPoint.topCommRingIso R).inv r)) = _ at h'
  rw [hring] at h'
  rw [RingedPoint.fromGlobalSections_app_top] at h'
  have htop : (TopologicalSpace.Opens.map (pointMap alpha).hom.base).obj
      (⊤ : TopologicalSpace.Opens RingedPoint.carrier) = (⊤ : TopologicalSpace.Opens X) := by
    ext y
    simp [pointMap, RingedPoint.baseMap]
  convert h' using 1 <;> try
    simp [pointStalkMap, RingedPoint.structureMapTop, RingedPoint.pushforwardTopIso,
      RingedPoint.baseMap, RingedSpace.globalSectionsToStalk]
  cases htop
  change (X.presheaf.Γgerm x) (alpha r) = _
  have hscalar : ((RingedPoint.topCommRingIso R).hom ≫ CommRingCat.ofHom alpha ≫
      (RingedPoint.pushforwardTopIso X).inv)
      ((RingedPoint.topCommRingIso R).inv r) = alpha r := by
    change (RingedPoint.pushforwardTopIso X).inv.hom
      (alpha ((RingedPoint.topCommRingIso R).hom
        ((RingedPoint.topCommRingIso R).inv r))) = alpha r
    have hri : (RingedPoint.topCommRingIso R).hom
        ((RingedPoint.topCommRingIso R).inv r) = r := by
      change ((RingedPoint.topCommRingIso R).inv ≫
        (RingedPoint.topCommRingIso R).hom) r = r
      rw [Iso.inv_hom_id]
      rfl
    rw [hri]
    rfl
  change (X.presheaf.Γgerm x) (alpha r) =
    X.presheaf.germ _ x _
      (((RingedPoint.topCommRingIso R).hom ≫ CommRingCat.ofHom alpha ≫
        (RingedPoint.pushforwardTopIso X).inv)
        ((RingedPoint.topCommRingIso R).inv r))
  rw [hscalar]
  have htop' : (TopologicalSpace.Opens.map (RingedPoint.baseMap X)).obj
      (⊤ : TopologicalSpace.Opens RingedPoint.carrier) = (⊤ : TopologicalSpace.Opens X) := by
    ext y
    simp [RingedPoint.baseMap]
  cases htop'
  rfl

/-- The canonical comparison from extension of scalars to the stalk of an associated module
sheaf. It is the extension/restriction adjoint transpose of the unit followed by the germ map. -/
@[stacks 01BH "associated-sheaf stalk comparison"]
noncomputable def stalkComparison
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (stalkExtensionFunctor alpha x).obj M ⟶ (stalkFunctor alpha x).obj M :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (X.globalSectionsToStalk alpha x)
    ((adjunction alpha).unit.app M ≫
      X.moduleGlobalSectionsToStalk alpha (obj alpha M) x)

set_option backward.isDefEq.respectTransparency false in
/-- The associated-sheaf stalk comparison is natural in the input module. -/
@[stacks 01BH "associated-sheaf stalk comparison naturality"]
theorem stalkComparison_naturality
    (alpha : R →+* X.globalSectionsRing) (x : X)
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (stalkExtensionFunctor alpha x).map f ≫ stalkComparison alpha N x =
      stalkComparison alpha M x ≫ (stalkFunctor alpha x).map f := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let k := X.globalSectionsToStalk alpha x
  change stalkComparison alpha N x
      ((stalkExtensionFunctor alpha x).map f
        ((1 : X.presheaf.stalk x) ⊗ₜ[R, (k)] m)) =
    (stalkFunctor alpha x).map f
      (stalkComparison alpha M x
        ((1 : X.presheaf.stalk x) ⊗ₜ[R, (k)] m))
  rw [ModuleCat.ExtendScalars.map_tmul]
  have hcomparison (P : ModuleCat.{u} R) (p : P) :
      stalkComparison alpha P x ((1 : X.presheaf.stalk x) ⊗ₜ[R, (k)] p) =
        TopCat.Presheaf.Γgerm (obj alpha P).val.presheaf x
          ((adjunction alpha).unit.app P p) := by
    change (1 : X.presheaf.stalk x) •
      TopCat.Presheaf.Γgerm (obj alpha P).val.presheaf x
        ((adjunction alpha).unit.app P p) = _
    exact one_smul _ _
  rw [hcomparison N (f m), hcomparison M m]
  have hunit := congrArg (fun g => g m) ((adjunction alpha).unit.naturality f)
  change (adjunction alpha).unit.app N (f m) =
    ((functor alpha).map f).val.app (Opposite.op ⊤)
      ((adjunction alpha).unit.app M m) at hunit
  rw [hunit]
  exact (SheafOfModules.stalkFunctorOfCommRing_map_germ ((functor alpha).map f)
    ⊤ x trivial ((adjunction alpha).unit.app M m)).symm

/-- The inverse morphism of the associated-sheaf stalk comparison.  This named component is the
canonical inverse used by the objectwise and functorial stalk APIs below. -/
@[stacks 01BH "inverse associated-sheaf stalk comparison"]
noncomputable def stalkComparisonInv
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (stalkFunctor alpha x).obj M ⟶ (stalkExtensionFunctor alpha x).obj M :=
  (RingedSpace.Hom.pullbackStalkIso (pointMap alpha)
      (RingedPoint.Module.sheaf R M) x).inv ≫
    (ModuleCat.extendScalars (pointStalkMap alpha x)).map
      (RingedPoint.Module.stalkModuleIso R M).inv ≫
    (ModuleCat.extendScalarsComp
      (RingedPoint.stalkIso R).inv.hom (pointStalkMap alpha x)).inv.app M ≫
    (eqToIso (congrArg
      (fun k : R →+* X.presheaf.stalk x ↦
        (ModuleCat.extendScalars k).obj M)
      (pointStalkMap_comp alpha x))).hom

set_option backward.isDefEq.respectTransparency false in
/-- The associated-sheaf stalk comparison followed by its named inverse is the identity. -/
@[simp, stacks 01BH "associated-sheaf stalk comparison forward-inverse law"]
theorem stalkComparison_hom_inv_id
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    stalkComparison alpha M x ≫ stalkComparisonInv alpha M x = 𝟙 _ := by
  have hvalue (m : M) :
      RingedSpace.Hom.pullbackStalkUnitHom (pointMap alpha)
          (RingedPoint.Module.sheaf R M) x
          (RingedPoint.Module.stalkComparisonValue R M m) =
        TopCat.Presheaf.Γgerm (obj alpha M).val.presheaf x
          (((RingedSpace.Hom.pullbackPushforwardAdjunction (pointMap alpha)).unit.app
            (RingedPoint.Module.sheaf R M)).val.app (Opposite.op ⊤)
              ((RingedPoint.Module.topValueIso R M).inv m)) := by
    unfold RingedSpace.Hom.pullbackStalkUnitHom RingedPoint.Module.stalkComparisonValue
    rw [ConcreteCategory.comp_apply]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u})
      ⊤ ((pointMap alpha).hom.base x) trivial
      ((SheafOfModules.toSheaf (RingedPoint.of R).ringCatSheaf).map
        ((RingedSpace.Hom.pullbackPushforwardAdjunction (pointMap alpha)).unit.app
          (RingedPoint.Module.sheaf R M))).hom
      ((RingedPoint.Module.topValueIso R M).inv m)]
    change (TopCat.Presheaf.germ _ _ _ _ ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat (pointMap alpha).hom.base
        (obj alpha M).val.presheaf x) _ = _
    rw [TopCat.Presheaf.stalkPushforward_germ]
    rfl
  let e : (stalkExtensionFunctor alpha x).obj M ≅ (stalkFunctor alpha x).obj M :=
    (eqToIso (congrArg
      (fun k : R →+* X.presheaf.stalk x ↦ (ModuleCat.extendScalars k).obj M)
      (pointStalkMap_comp alpha x))).symm ≪≫
    (ModuleCat.extendScalarsComp
      (RingedPoint.stalkIso R).inv.hom (pointStalkMap alpha x)).app M ≪≫
    (ModuleCat.extendScalars (pointStalkMap alpha x)).mapIso
      (RingedPoint.Module.stalkModuleIso R M) ≪≫
    RingedSpace.Hom.pullbackStalkIso (pointMap alpha) (RingedPoint.Module.sheaf R M) x
  have h : stalkComparison alpha M x = e.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    have hcast (k : R →+* X.presheaf.stalk x)
        (hk : (pointStalkMap alpha x).comp (RingedPoint.stalkIso R).inv.hom = k) :
        (eqToIso (congrArg
          (fun k : R →+* X.presheaf.stalk x ↦ (ModuleCat.extendScalars k).obj M)
          hk)).inv ((1 : X.presheaf.stalk x) ⊗ₜ[R, (k)] m) =
        (1 : X.presheaf.stalk x) ⊗ₜ[
          R, ((pointStalkMap alpha x).comp (RingedPoint.stalkIso R).inv.hom)] m := by
      cases hk
      rfl
    change stalkComparison alpha M x
      ((1 : X.presheaf.stalk x) ⊗ₜ[R, (X.globalSectionsToStalk alpha x)] m) = _
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
      ConcreteCategory.comp_apply]
    rw [hcast _ (pointStalkMap_comp alpha x)]
    erw [ModuleCat.extendScalarsComp_hom_app_one_tmul
      (RingedPoint.stalkIso R).inv.hom (pointStalkMap alpha x) M m]
    change stalkComparison alpha M x
        ((1 : X.presheaf.stalk x) ⊗ₜ[R, (X.globalSectionsToStalk alpha x)] m) =
      (RingedSpace.Hom.pullbackStalkIso (pointMap alpha)
        (RingedPoint.Module.sheaf R M) x).hom
        ((1 : X.presheaf.stalk x) ⊗ₜ[
          (RingedPoint.of R).presheaf.stalk RingedPoint.point, (pointStalkMap alpha x)]
          ((RingedPoint.Module.stalkModuleIso R M).hom
            ((1 : (RingedPoint.of R).presheaf.stalk RingedPoint.point) ⊗ₜ[
              R, (RingedPoint.stalkIso R).inv.hom] m)))
    rw [RingedPoint.Module.stalkModuleIso_hom R M,
      RingedPoint.Module.stalkComparison_one_tmul R M m]
    change (1 : X.presheaf.stalk x) •
        TopCat.Presheaf.Γgerm (obj alpha M).val.presheaf x
          ((adjunction alpha).unit.app M m) =
      (1 : X.presheaf.stalk x) •
        RingedSpace.Hom.pullbackStalkUnitHom (pointMap alpha)
          (RingedPoint.Module.sheaf R M) x (RingedPoint.Module.stalkComparisonValue R M m)
    rw [one_smul, one_smul, hvalue]
    rfl
  have heinv : e.inv = stalkComparisonInv alpha M x := by
    simp only [e, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv,
      stalkComparisonInv, Category.assoc]
  rw [h, ← heinv]
  exact e.hom_inv_id

set_option backward.isDefEq.respectTransparency false in
/-- The named inverse followed by the associated-sheaf stalk comparison is the identity. -/
@[simp, stacks 01BH "associated-sheaf stalk comparison inverse-forward law"]
theorem stalkComparison_inv_hom_id
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    stalkComparisonInv alpha M x ≫ stalkComparison alpha M x = 𝟙 _ := by
  haveI : IsIso (stalkComparisonInv alpha M x) := by
    dsimp only [stalkComparisonInv]
    infer_instance
  apply (cancel_mono (stalkComparisonInv alpha M x)).mp
  rw [Category.assoc, stalkComparison_hom_inv_id, Category.comp_id, Category.id_comp]

/-- The associated-sheaf stalk comparison as literal isomorphism data. -/
@[stacks 01BH "associated-sheaf stalk comparison isomorphism"]
noncomputable def stalkComparisonIso
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (stalkExtensionFunctor alpha x).obj M ≅ (stalkFunctor alpha x).obj M where
  hom := stalkComparison alpha M x
  inv := stalkComparisonInv alpha M x
  hom_inv_id := stalkComparison_hom_inv_id alpha M x
  inv_hom_id := stalkComparison_inv_hom_id alpha M x

/-- The canonical associated-sheaf stalk comparison is an isomorphism. -/
@[stacks 01BH "associated-sheaf stalk comparison is an isomorphism", instance]
noncomputable instance stalkComparison_isIso
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    IsIso (stalkComparison alpha M x) :=
  (stalkComparisonIso alpha M x).isIso_hom

/-- The forward map of `stalkComparisonIso` is the canonical comparison. -/
@[simp, stacks 01BH "associated-sheaf stalk comparison isomorphism hom"]
theorem stalkComparisonIso_hom
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (stalkComparisonIso alpha M x).hom = stalkComparison alpha M x := rfl

/-- The inverse map of `stalkComparisonIso` is the named stalk comparison inverse. -/
@[simp, stacks 01BH "associated-sheaf stalk comparison isomorphism inverse"]
theorem stalkComparisonIso_inv
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (stalkComparisonIso alpha M x).inv = stalkComparisonInv alpha M x := rfl

/-- The inverse stalk comparison is natural in the input module. -/
@[reassoc, stacks 01BH "associated-sheaf stalk inverse naturality"]
theorem stalkComparisonInv_naturality
    (alpha : R →+* X.globalSectionsRing) (x : X)
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (stalkFunctor alpha x).map f ≫ stalkComparisonInv alpha N x =
      stalkComparisonInv alpha M x ≫ (stalkExtensionFunctor alpha x).map f := by
  apply (cancel_mono (stalkComparison alpha N x)).mp
  rw [Category.assoc, stalkComparison_inv_hom_id, Category.comp_id,
    Category.assoc, stalkComparison_naturality, ← Category.assoc,
    stalkComparison_inv_hom_id, Category.id_comp]

/-- The associated-sheaf stalk comparisons form a natural transformation in the input
module. -/
@[stacks 01BH "associated-sheaf stalk natural transformation"]
noncomputable def stalkFunctorNatTrans
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    stalkExtensionFunctor alpha x ⟶ stalkFunctor alpha x where
  app M := stalkComparison alpha M x
  naturality _ _ f := stalkComparison_naturality alpha x f

/-- The named inverse associated-sheaf stalk comparisons form a natural transformation in the
input module. -/
@[stacks 01BH "inverse associated-sheaf stalk natural transformation"]
noncomputable def stalkFunctorInvNatTrans
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    stalkFunctor alpha x ⟶ stalkExtensionFunctor alpha x where
  app M := stalkComparisonInv alpha M x
  naturality _ _ f := stalkComparisonInv_naturality alpha x f

/-- The associated-sheaf stalk comparison transformation followed by its named inverse is the
identity. -/
@[simp, stacks 01BH "associated-sheaf stalk natural forward-inverse law"]
theorem stalkFunctorNatTrans_hom_inv_id
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    stalkFunctorNatTrans alpha x ≫ stalkFunctorInvNatTrans alpha x = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  exact stalkComparison_hom_inv_id alpha M x

/-- The named inverse associated-sheaf stalk transformation followed by the comparison is the
identity. -/
@[simp, stacks 01BH "associated-sheaf stalk natural inverse-forward law"]
theorem stalkFunctorNatTrans_inv_hom_id
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    stalkFunctorInvNatTrans alpha x ≫ stalkFunctorNatTrans alpha x = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  exact stalkComparison_inv_hom_id alpha M x

/-- Lemma 17.10.5 (5) (01BH): extension of scalars from global sections to the stalk is naturally
isomorphic to taking the stalk of the associated module sheaf. -/
@[stacks 01BH "(5)"]
noncomputable def stalkFunctorIso
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    stalkExtensionFunctor alpha x ≅ stalkFunctor alpha x where
  hom := stalkFunctorNatTrans alpha x
  inv := stalkFunctorInvNatTrans alpha x
  hom_inv_id := stalkFunctorNatTrans_hom_inv_id alpha x
  inv_hom_id := stalkFunctorNatTrans_inv_hom_id alpha x

/-- A component of `stalkFunctorIso` is the literal associated-sheaf stalk comparison
isomorphism. -/
@[simp, stacks 01BH "associated-sheaf stalk natural isomorphism component"]
theorem stalkFunctorIso_app
    (alpha : R →+* X.globalSectionsRing) (x : X) (M : ModuleCat.{u} R) :
    (stalkFunctorIso alpha x).app M = stalkComparisonIso alpha M x := rfl

/-- The forward natural transformation of `stalkFunctorIso` is the comparison family. -/
@[simp, stacks 01BH "associated-sheaf stalk natural isomorphism hom"]
theorem stalkFunctorIso_hom
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    (stalkFunctorIso alpha x).hom = stalkFunctorNatTrans alpha x := rfl

/-- The inverse natural transformation of `stalkFunctorIso` is the named inverse family. -/
@[simp, stacks 01BH "associated-sheaf stalk natural isomorphism inverse"]
theorem stalkFunctorIso_inv
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    (stalkFunctorIso alpha x).inv = stalkFunctorInvNatTrans alpha x := rfl

/-- A forward component of `stalkFunctorIso` is the canonical associated-sheaf stalk
comparison. -/
@[simp, stacks 01BH "associated-sheaf stalk natural isomorphism hom component"]
theorem stalkFunctorIso_hom_app
    (alpha : R →+* X.globalSectionsRing) (x : X) (M : ModuleCat.{u} R) :
    (stalkFunctorIso alpha x).hom.app M = stalkComparison alpha M x := rfl

/-- An inverse component of `stalkFunctorIso` is the named associated-sheaf stalk comparison
inverse. -/
@[simp, stacks 01BH "associated-sheaf stalk natural isomorphism inverse component"]
theorem stalkFunctorIso_inv_app
    (alpha : R →+* X.globalSectionsRing) (x : X) (M : ModuleCat.{u} R) :
    (stalkFunctorIso alpha x).inv.app M = stalkComparisonInv alpha M x := rfl

/-- The objectwise associated-sheaf stalk formula. -/
@[stacks 01BH "stalk formula"]
noncomputable abbrev stalkIso
    (alpha : R →+* X.globalSectionsRing) (M : ModuleCat.{u} R) (x : X) :
    (ModuleCat.extendScalars (X.globalSectionsToStalk alpha x)).obj M ≅
      X.stalkModuleCat (obj alpha M) x :=
  (stalkFunctorIso alpha x).app M

end AlgebraicGeometry.RingedSpace.Module.Associated
