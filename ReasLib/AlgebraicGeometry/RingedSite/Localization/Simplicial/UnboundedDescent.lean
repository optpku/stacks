module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.AlgebraicGeometry.RingedSite.FiberwiseSerre.Simplicial
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.ModuleDescent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.DerivedModuleDescent

/-!
# Unbounded hypercovering equivalence on cohomology-in subcategories

If `K` is a hypercovering of the terminal presheaf and `A_U` is a fiberwise weak Serre family,
the derived inverse image `La^*` implements an equivalence
`D_A(O_C) ≌ D_{A_total}(O)` with quasi-inverse `Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open RingedSite
open RingedSite.FiberwiseSerre
open RingedSite.Hom
open RingedSite.Localization
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe ι wι u v w

namespace RingedSite.Localization.AtSimplicialSR

open SemiRepresentableFamily
  (OverSite overTopology overSiteDiagram overSiteTotalTopology totalForget overMap)

-- Local instance justification (defeq pin): `Hom.moduleCat_hasDerivedCategory` is reducible to `HasDerivedCategory.standard` and is not global; cohomologyIn FullSubcategory and `toAmbient.modulePullbackDerived`/`modulePushforwardDerived` must share that same derived-category instance.
attribute [local instance] Hom.moduleCat_hasDerivedCategory

variable {X : RingedSite.{u, v, w}}
variable [h_eq : HasEqualizers X.carrier] [h_pb : HasPullbacks X.carrier]
include h_eq h_pb
variable [UnivLE.{max u v, w}]
variable [X.siteTopology.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ U : X, (X.siteTopology.over U).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ {U V : X} (f : V ⟶ U),
    (SheafOfModules.restrictScalars.{w} (relocalization X f).structureMap).IsRightAdjoint]
variable (A : FiberwiseSerre.{wι, u, v, w} X)
variable (K : HypercoveringOf.Terminal.{ι} X.siteTopology)
variable [UnivLE.{max ι u v, w}]
variable [HasSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [HasWeakSheafify (overSiteTotalTopology X.siteTopology K.simplicial) (Type w)]
variable [∀ n : SimplexCategory,
    HasSheafify (overTopology X.siteTopology (K.simplicial.obj (op n))) (Type w)]
variable [∀ n : SimplexCategory,
    HasWeakSheafify (overTopology X.siteTopology (K.simplicial.obj (op n))) (Type w)]
variable [∀ P : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ ⥤ Type w,
    (totalForget K.simplicial).op.HasPointwiseRightKanExtension P]
variable [∀ n : SimplexCategory, ∀ P : (OverSite (K.simplicial.obj (op n)))ᵒᵖ ⥤ Type w,
    (Grothendieck.ι (overSiteDiagram K.simplicial) (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    ∀ P : (OverSite (K.simplicial.obj (op n)))ᵒᵖ ⥤ Type w,
      (overMap (K.simplicial.map φ.op)).op.HasPointwiseRightKanExtension P]
variable [(overSiteTotalTopology X.siteTopology K.simplicial).HasSheafCompose
    (CategoryTheory.forget RingCat.{w})]
variable [∀ n : SimplexCategory,
    (overTopology X.siteTopology (K.simplicial.obj (op n))).HasSheafCompose
      (CategoryTheory.forget RingCat.{w})]
variable [(SheafOfModules.restrictScalars.{w}
    (toAmbient K.simplicial).structureMap).IsRightAdjoint]
variable [∀ n : SimplexCategory,
    (SheafOfModules.restrictScalars.{w}
      (stageIncl K.simplicial n).structureMap).IsRightAdjoint]
variable [∀ {m n : SimplexCategory} (φ : m ⟶ n),
    (SheafOfModules.restrictScalars.{w}
      (stageMap K.simplicial φ).structureMap).IsRightAdjoint]
variable [ToposHom.HasModulePullbackDerived (toAmbient K.simplicial)]
variable [ToposHom.HasModulePushforwardDerived (toAmbient K.simplicial)]
variable [ToposHom.HasModuleDerivedAdjunction (toAmbient K.simplicial)]

/-- `La^*` sends derived objects with cohomology in `A` to derived objects with cohomology in
`A_total`. -/
theorem mapsPullbackDerived :
    DerivedCategory.cohomologyIn A.global ≤
      (DerivedCategory.cohomologyIn (A.total K.simplicial)).inverseImage
        (toAmbient K.simplicial).modulePullbackDerived := sorry

/-- The functor `La^*` corestricted to `D_A(O_C) ⥤ D_{A_total}(O)`. -/
def pullbackFunctor :
    (DerivedCategory.cohomologyIn A.global).FullSubcategory ⥤
      (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory :=
  FullSubcategory.restrict (toAmbient K.simplicial).modulePullbackDerived
    (mapsPullbackDerived A K)

/-- Forgetting `D_{A_total}(O)` recovers `La^*` after the cohomology-in inclusion. -/
def pullbackFunctor_comp_ι :
    pullbackFunctor A K ⋙ (DerivedCategory.cohomologyIn (A.total K.simplicial)).ι ≅
      (DerivedCategory.cohomologyIn A.global).ι ⋙
        (toAmbient K.simplicial).modulePullbackDerived :=
  FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePullbackDerived
    (mapsPullbackDerived A K)

/-- `Ra_*` sends derived objects with cohomology in `A_total` to derived objects with
cohomology in `A`. -/
theorem mapsPushforwardDerived :
    DerivedCategory.cohomologyIn (A.total K.simplicial) ≤
      (DerivedCategory.cohomologyIn A.global).inverseImage
        (toAmbient K.simplicial).modulePushforwardDerived := sorry

/-- The functor `Ra_*` restricted from `D_{A_total}(O)` to `D_A(O_C)`. -/
def pushforwardFunctor :
    (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory ⥤
      (DerivedCategory.cohomologyIn A.global).FullSubcategory :=
  FullSubcategory.restrict (toAmbient K.simplicial).modulePushforwardDerived
    (mapsPushforwardDerived A K)

/-- Forgetting `D_A(O_C)` recovers `Ra_*` after the cohomology-in inclusion. -/
def pushforwardFunctor_comp_ι :
    pushforwardFunctor A K ⋙ (DerivedCategory.cohomologyIn A.global).ι ≅
      (DerivedCategory.cohomologyIn (A.total K.simplicial)).ι ⋙
        (toAmbient K.simplicial).modulePushforwardDerived :=
  FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePushforwardDerived
    (mapsPushforwardDerived A K)

/-- The canonical derived pullback--pushforward adjunction restricts to the
cohomology-in full subcategories. -/
def cohomologyInDerivedAdjunction : pullbackFunctor A K ⊣ pushforwardFunctor A K :=
  FullSubcategory.adjunction (toAmbient K.simplicial).modulePullbackDerived
    (toAmbient K.simplicial).modulePushforwardDerived
    (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial))
    (mapsPullbackDerived A K) (mapsPushforwardDerived A K)

/-- The restricted unit is the actual ToposHom derived unit after inclusion. -/
theorem cohomologyInDerivedAdjunction_unit_app
    (E : (DerivedCategory.cohomologyIn A.global).FullSubcategory) :
    (DerivedCategory.cohomologyIn A.global).ι.map
        ((cohomologyInDerivedAdjunction A K).unit.app E) =
      (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).unit.app E.obj := by
  have h := (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).map_restrictFullyFaithful_unit_app
    (DerivedCategory.cohomologyIn A.global).fullyFaithfulι
    (DerivedCategory.cohomologyIn (A.total K.simplicial)).fullyFaithfulι
    (FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePullbackDerived
      (mapsPullbackDerived A K)).symm
    (FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePushforwardDerived
      (mapsPushforwardDerived A K)).symm E
  simp only [Iso.symm_hom, FullSubcategory.restrict.compιIso_inv_app] at h
  refine h.trans ?_
  change (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).unit.app E.obj ≫
      (toAmbient K.simplicial).modulePushforwardDerived.map
        (𝟙 ((toAmbient K.simplicial).modulePullbackDerived.obj E.obj)) ≫ 𝟙 _ = _
  rw [(toAmbient K.simplicial).modulePushforwardDerived.map_id
    ((toAmbient K.simplicial).modulePullbackDerived.obj E.obj)]
  simp only [Category.comp_id]
  exact Category.comp_id _

/-- The restricted counit is the actual ToposHom derived counit after inclusion. -/
theorem cohomologyInDerivedAdjunction_counit_app
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    (DerivedCategory.cohomologyIn (A.total K.simplicial)).ι.map
        ((cohomologyInDerivedAdjunction A K).counit.app G) =
      (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).counit.app G.obj := by
  have h := (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).map_restrictFullyFaithful_counit_app
    (DerivedCategory.cohomologyIn A.global).fullyFaithfulι
    (DerivedCategory.cohomologyIn (A.total K.simplicial)).fullyFaithfulι
    (FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePullbackDerived
      (mapsPullbackDerived A K)).symm
    (FullSubcategory.restrict.compιIso (toAmbient K.simplicial).modulePushforwardDerived
      (mapsPushforwardDerived A K)).symm G
  simp only [Iso.symm_inv, FullSubcategory.restrict.compιIso_hom_app] at h
  refine h.trans ?_
  change 𝟙 _ ≫ (toAmbient K.simplicial).modulePullbackDerived.map
      (𝟙 ((toAmbient K.simplicial).modulePushforwardDerived.obj G.obj)) ≫
        (ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).counit.app G.obj = _
  rw [(toAmbient K.simplicial).modulePullbackDerived.map_id
    ((toAmbient K.simplicial).modulePushforwardDerived.obj G.obj)]
  simp only [Category.id_comp]

/-- The unit of the restricted derived adjunction is invertible on every object
with global fiberwise cohomology. -/
theorem cohomologyInUnit_app_isIso
    (E : (DerivedCategory.cohomologyIn A.global).FullSubcategory) :
    IsIso ((cohomologyInDerivedAdjunction A K).unit.app E) := by
  have h : IsIso
      ((ToposHom.moduleDerivedAdjunction (toAmbient K.simplicial)).unit.app E.obj) :=
    derivedUnit_app_isIso K E.obj
  have : IsIso ((DerivedCategory.cohomologyIn A.global).ι.map
      ((cohomologyInDerivedAdjunction A K).unit.app E)) :=
    (cohomologyInDerivedAdjunction_unit_app A K E).symm ▸ h
  exact isIso_of_reflects_iso _ (DerivedCategory.cohomologyIn A.global).ι

/-- The counit of the restricted derived adjunction is invertible on every object
with cartesian degreewise fiberwise cohomology. -/
theorem cohomologyInCounit_app_isIso
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    IsIso ((cohomologyInDerivedAdjunction A K).counit.app G) := sorry

/-- The specified restricted counit with its unique inverse. Its invertibility
obligation is precisely `cohomologyInCounit_app_isIso`. -/
def cohomologyInCounitIso
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    (pushforwardFunctor A K ⋙ pullbackFunctor A K).obj G ≅ G :=
  @asIso _ _ _ _ ((cohomologyInDerivedAdjunction A K).counit.app G)
    (cohomologyInCounit_app_isIso A K G)

@[simp]
theorem cohomologyInCounitIso_hom
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    (cohomologyInCounitIso A K G).hom =
      (cohomologyInDerivedAdjunction A K).counit.app G := rfl

/-- The inverse law is stated on the cohomology-in target, where the counit
is required to be invertible. -/
theorem cohomologyInCounitIso_hom_inv_id
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    (cohomologyInDerivedAdjunction A K).counit.app G ≫
        (cohomologyInCounitIso A K G).inv = 𝟙 _ :=
  (cohomologyInCounitIso A K G).hom_inv_id

/-- The other inverse law for the specified counit on the target subcategory. -/
theorem cohomologyInCounitIso_inv_hom_id
    (G : (DerivedCategory.cohomologyIn (A.total K.simplicial)).FullSubcategory) :
    (cohomologyInCounitIso A K G).inv ≫
        (cohomologyInDerivedAdjunction A K).counit.app G = 𝟙 _ :=
  (cohomologyInCounitIso A K G).inv_hom_id

/-- Derived augmentation pullback on a terminal hypercovering is an equivalence
between the global and cartesian degreewise fiberwise cohomology subcategories. -/
theorem pullbackFunctor_isEquivalence : (pullbackFunctor A K).IsEquivalence := by
  letI : IsIso (cohomologyInDerivedAdjunction A K).unit := by
    letI := cohomologyInUnit_app_isIso A K
    exact NatIso.isIso_of_isIso_app _
  letI : IsIso (cohomologyInDerivedAdjunction A K).counit := by
    letI := cohomologyInCounit_app_isIso A K
    exact NatIso.isIso_of_isIso_app _
  exact (cohomologyInDerivedAdjunction A K).toEquivalence.isEquivalence_functor

end RingedSite.Localization.AtSimplicialSR

end
