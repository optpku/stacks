module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import Mathlib.Algebra.Homology.Functor
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology presheaves of derived pushforwards on ringed spaces

The canonical presheaf is obtained by restricting the ringed-site cohomology presheaf along the
opens-site morphism.  Its comparison with open hypercohomology is explicit: these two models are
canonically isomorphic, but are not treated as definitionally equal.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.Cohomology

-- Use the proved opens-site Grothendieck witness for the actual source models.
attribute [local instance] RingedSpace.Modules.isGrothendieckAbelian

variable {X Y : RingedSpace.{u}}

/-- The presheaf on `Y` whose value over `V` is the degree-`q` cohomology of `K` over the inverse
image of `V`, modeled by restriction of the opens-ringed-site cohomology presheaf. -/
@[stacks 0D5X "preimage cohomology presheaf"]
abbrev preimagePresheaf (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    (Opens Y.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u} := by
  letI : IsGrothendieckAbelian.{u} (RingedSite.ModuleCat.{u} X.opensRingedSite) :=
    RingedSpace.Modules.isGrothendieckAbelian X
  exact (Opens.map f.hom.base).op ⋙
    RingedSite.Hom.ModuleDerived.cohomologyPresheaf X.opensRingedSite K q

/-- The presheaf `V ↦ H^q(f⁻¹(V), K)` with its `𝒪_Y(V)`-module structure,
induced by the structure-sheaf morphism of `f`. -/
@[stacks 0D5X "module-valued preimage cohomology presheaf"]
abbrev preimageModulePresheaf (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    PresheafOfModules.{u} Y.ringCatSheaf.obj := by
  letI : IsGrothendieckAbelian.{u} (RingedSite.ModuleCat.{u} X.opensRingedSite) :=
    RingedSpace.Modules.isGrothendieckAbelian X
  exact (PresheafOfModules.pushforward (opensRingedSiteHom f).structureSheafMap.hom).obj
    (RingedSite.Hom.ModuleDerived.moduleCohomologyPresheaf X.opensRingedSite K q)

/-- Forgetting the module-valued preimage presheaf gives the existing additive model. -/
@[stacks 0D5X "forgetting the preimage-cohomology module structure"]
theorem preimageModulePresheaf_forget_isomorphic
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).obj
        (preimageModulePresheaf f K q))
      (preimagePresheaf f K q) := by
  obtain ⟨e⟩ := RingedSite.Hom.ModuleDerived.moduleCohomologyPresheaf_forget_isomorphic
    X.opensRingedSite K q
  exact ⟨Functor.isoWhiskerLeft (opensRingedSiteHom f).base.op e⟩

section NativeOpenComparison

set_option backward.isDefEq.respectTransparency false

/-- Ordinary additive sections, with their actual restriction maps in the open variable. -/
def sectionsPresheaf (X : RingedSpace.{u}) :
    (Opens X.carrier)ᵒᵖ ⥤ (X.Modules ⥤ AddCommGrpCat.{u}) :=
  (SheafOfModules.toSheaf.{u} X.ringCatSheaf ⋙
    sheafToPresheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).flip

local instance sectionsPresheaf_obj_additive (X : RingedSpace.{u})
    (U : (Opens X.carrier)ᵒᵖ) : ((sectionsPresheaf X).obj U).Additive where
  map_add := by intros; rfl

/-- Pin exact forgetting to the proved componentwise colimit construction in
mathlib, rather than the legacy finite-colimit compatibility instance. -/
local instance nativeSectionsForget_preservesFiniteColimits (X : RingedSpace.{u})
    (U : Opens X.carrier) :
    CategoryTheory.Limits.PreservesFiniteColimits
      (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}) where
  preservesFiniteColimits J _ _ :=
    ModuleCat.forget₂PreservesColimitsOfShape.{u, u, 0, 0} (sectionsRingOnOpen X U) J

/-- The native module-derived sections functor followed by exact forgetting of
scalars, with the finite-colimit proof fixed by the actual mathlib construction. -/
abbrev nativeDerivedSectionsFunctor (X : RingedSpace.{u}) (U : Opens X.carrier) :
    ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  moduleDerivedSectionsAtOpen X U ⋙
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).mapDerivedCategory

/-- This is definitionally the historical native additive-sections functor;
only its proof of finite-colimit preservation has been supplied explicitly. -/
theorem nativeDerivedSectionsFunctor_eq (X : RingedSpace.{u}) (U : Opens X.carrier) :
    nativeDerivedSectionsFunctor X U = moduleDerivedSectionsAtOpenToAb X U := rfl

/-- Sections of cochain complexes, including the ordinary open restrictions. -/
def sectionsCochainPresheaf (X : RingedSpace.{u}) :
    (Opens X.carrier)ᵒᵖ ⥤
      (CochainComplex X.Modules ℤ ⥤ DerivedCategory AddCommGrpCat.{u}) where
  obj U := Functor.RightDerived.Cochain.toDerived ((sectionsPresheaf X).obj U)
  map i := Functor.whiskerRight
    (NatTrans.mapHomologicalComplex ((sectionsPresheaf X).map i) (ComplexShape.up ℤ))
    DerivedCategory.Q
  map_id U :=
    (congrArg (fun τ ↦ Functor.whiskerRight
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) DerivedCategory.Q)
      ((sectionsPresheaf X).map_id U)).trans
        ((congrArg (fun τ ↦ Functor.whiskerRight τ DerivedCategory.Q)
          (NatTrans.mapHomologicalComplex_id (ComplexShape.up ℤ)
            ((sectionsPresheaf X).obj U))).trans (Functor.whiskerRight_id' _))
  map_comp i j :=
    (congrArg (fun τ ↦ Functor.whiskerRight
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) DerivedCategory.Q)
      ((sectionsPresheaf X).map_comp i j)).trans
        ((congrArg (fun τ ↦ Functor.whiskerRight τ DerivedCategory.Q)
          (NatTrans.mapHomologicalComplex_comp (ComplexShape.up ℤ)
            ((sectionsPresheaf X).map i) ((sectionsPresheaf X).map j))).trans
              (Functor.whiskerRight_comp _ _ _))

local instance sectionsCochainPresheaf_hasRightDerived (X : RingedSpace.{u})
    (U : (Opens X.carrier)ᵒᵖ) :
    Functor.HasRightDerivedFunctor ((sectionsCochainPresheaf X).obj U)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  Functor.KInjectiveModel.hasRightDerived.{u} ((sectionsPresheaf X).obj U)

/-- Derive the actual restriction transformation on cochain sections. Thus this
presheaf uses restriction between different opens, before taking homology. -/
def derivedSectionsPresheaf (X : RingedSpace.{u}) :
    (Opens X.carrier)ᵒᵖ ⥤ (ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u}) where
  obj U := ((sectionsCochainPresheaf X).obj U).totalRightDerived DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
  map i := Functor.RightDerived.mapNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    ((sectionsCochainPresheaf X).map i)
  map_id U :=
    (congrArg (fun τ ↦ Functor.RightDerived.mapNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) τ)
      ((sectionsCochainPresheaf X).map_id U)).trans
        (Functor.RightDerived.mapNatTrans.id _ _ _)
  map_comp i j :=
    (congrArg (fun τ ↦ Functor.RightDerived.mapNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) τ)
      ((sectionsCochainPresheaf X).map_comp i j)).trans
        (Functor.RightDerived.mapNatTrans.comp _ _ _ _)

/-- The derived open restriction is fixed by the ordinary restriction and the
native total-derived units, rather than by an arbitrarily chosen isomorphism. -/
theorem derivedSectionsPresheaf_map_unit (X : RingedSpace.{u})
    {U V : (Opens X.carrier)ᵒᵖ} (i : U ⟶ V) (I : CochainComplex X.Modules ℤ) :
    (Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj U)).app I ≫
        ((derivedSectionsPresheaf X).map i).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex ((sectionsPresheaf X).map i)
          (ComplexShape.up ℤ)).app I) ≫
        (Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj V)).app I :=
  Functor.RightDerived.mapNatTrans.fac_app DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
    ((sectionsCochainPresheaf X).map i) I

/-- Forgetting section-ring scalars commutes with native total-derived sections.
Both directions use the same K-injective model and the specified universal units. -/
def nativeDerivedSectionsIso (X : RingedSpace.{u}) (U : (Opens X.carrier)ᵒᵖ) :
    nativeDerivedSectionsFunctor X U.unop ≅ (derivedSectionsPresheaf X).obj U := by
  let F := moduleSectionsEvaluationFunctor X U.unop
  let G := forget₂ (ModuleCat (sectionsRingOnOpen X U.unop)) AddCommGrpCat.{u}
  letI : (F ⋙ G).Additive := sectionsPresheaf_obj_additive X U
  letI : Functor.HasRightDerivedFunctor (Functor.RightDerived.Cochain.toDerived (F ⋙ G))
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    sectionsCochainPresheaf_hasRightDerived X U
  exact Functor.KInjectiveModel.postcomposeTotalRightDerivedIso.{u} F G

/-- Native `RΓ(U, K)` after forgetting section-ring scalars, with the derived
restriction maps transported by the specified exact-postcomposition comparison. -/
def nativeDerivedSectionsPresheaf (X : RingedSpace.{u}) :
    (Opens X.carrier)ᵒᵖ ⥤ (ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u}) :=
  (derivedSectionsPresheaf X).copyObj
    (fun U ↦ nativeDerivedSectionsFunctor X U.unop)
    (fun U ↦ (nativeDerivedSectionsIso X U).symm)

/-- Native derived restrictions along nested open inclusions compose. -/
theorem nativeDerivedSectionsPresheaf_restriction_comp (X : RingedSpace.{u})
    (K : ModuleDerived X) {U V W : Opens X.carrier} (i : V ≤ U) (j : W ≤ V) :
    ((nativeDerivedSectionsPresheaf X).map (homOfLE (j.trans i)).op).app K =
      ((nativeDerivedSectionsPresheaf X).map (homOfLE i).op).app K ≫
        ((nativeDerivedSectionsPresheaf X).map (homOfLE j).op).app K := by
  exact congrArg (fun a ↦ a.app K)
    ((nativeDerivedSectionsPresheaf X).map_comp (homOfLE i).op (homOfLE j).op)

/-- Identity inclusion induces the identity on native derived sections. -/
theorem nativeDerivedSectionsPresheaf_restriction_id (X : RingedSpace.{u})
    (K : ModuleDerived X) (U : Opens X.carrier) :
    ((nativeDerivedSectionsPresheaf X).map (homOfLE (le_refl U)).op).app K =
      𝟙 ((nativeDerivedSectionsFunctor X U).obj K) := by
  exact congrArg (fun a ↦ a.app K) ((nativeDerivedSectionsPresheaf X).map_id (op U))

/-- Exact forgetting of section-ring scalars identifies derived additive homology
with the native module-valued definition of open hypercohomology. -/
def nativeOpenHypercohomologyIso (X : RingedSpace.{u}) (K : ModuleDerived X)
    (q : ℤ) (U : (Opens X.carrier)ᵒᵖ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (((nativeDerivedSectionsPresheaf X).obj U).obj K) ≅
      moduleOpenHypercohomology X U.unop K q :=
  RingedSite.Hom.modulePushforwardDerived.exactDerivedHomologyIso
    (forget₂ (ModuleCat (sectionsRingOnOpen X U.unop)) AddCommGrpCat.{u})
    ((moduleDerivedSectionsAtOpen X U.unop).obj K) q

/-- The native open hypercohomology groups, with restrictions induced from the
native derived-section functors. No comparison with a cohomology presheaf is used
in defining these restrictions. -/
def nativeOpenHypercohomologyPresheaf (X : RingedSpace.{u}) (K : ModuleDerived X)
    (q : ℤ) : (Opens X.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (nativeDerivedSectionsPresheaf X ⋙
    (evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).obj K ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).copyObj
      (fun U ↦ moduleOpenHypercohomology X U.unop K q)
      (nativeOpenHypercohomologyIso X K q)

/-- Hypercohomology restrictions along nested opens compose. -/
theorem nativeOpenHypercohomologyPresheaf_restriction_comp
    (X : RingedSpace.{u}) (K : ModuleDerived X) (q : ℤ)
    {U V W : Opens X.carrier} (i : V ≤ U) (j : W ≤ V) :
    (nativeOpenHypercohomologyPresheaf X K q).map (homOfLE (j.trans i)).op =
      (nativeOpenHypercohomologyPresheaf X K q).map (homOfLE i).op ≫
        (nativeOpenHypercohomologyPresheaf X K q).map (homOfLE j).op :=
  (nativeOpenHypercohomologyPresheaf X K q).map_comp (homOfLE i).op (homOfLE j).op

/-- Identity inclusion induces the identity on open hypercohomology. -/
theorem nativeOpenHypercohomologyPresheaf_restriction_id
    (X : RingedSpace.{u}) (K : ModuleDerived X) (q : ℤ) (U : Opens X.carrier) :
    (nativeOpenHypercohomologyPresheaf X K q).map (homOfLE (le_refl U)).op =
      𝟙 (moduleOpenHypercohomology X U K q) :=
  (nativeOpenHypercohomologyPresheaf X K q).map_id (op U)

set_option backward.isDefEq.respectTransparency false in
/-- A K-injective input computes the specified total-derived additive sections.
Only the already specified augmentation is inverted. -/
theorem derivedSectionsUnit_isIso (X : RingedSpace.{u}) (U : (Opens X.carrier)ᵒᵖ)
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    IsIso ((Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj U)).app I) := by
  let F := (sectionsPresheaf X).obj U
  letI := Functor.RightDerived.Homotopy.modelUnit_isIso.{u} F I
  let e := Functor.rightDerivedUnique
    (RF := Functor.KInjectiveModel.derived F)
    (RF' := Functor.RightDerived.Cochain.functor F)
    (α := Functor.KInjectiveModel.unit F)
    (α'₂ := Functor.RightDerived.Cochain.unit F)
    (W := HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ))
  have h : (Functor.KInjectiveModel.unit F).app I ≫
      e.hom.app (DerivedCategory.Q.obj I) =
        (Functor.RightDerived.Cochain.unit F).app I := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp] using
      (Functor.rightDerivedNatTrans_app (Functor.KInjectiveModel.derived F)
        (Functor.RightDerived.Cochain.functor F) (Functor.KInjectiveModel.unit F)
        (Functor.RightDerived.Cochain.unit F)
        (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) (𝟙 _) I)
  rw [← h]
  infer_instance

/-- On a K-injective complex the derived restriction is the actual restriction
of sections, conjugated only by the specified derived units. -/
theorem derivedSectionsPresheaf_map_onKInjective (X : RingedSpace.{u})
    {U V : (Opens X.carrier)ᵒᵖ} (i : U ⟶ V)
    (I : CochainComplex X.Modules ℤ) [I.IsKInjective] :
    ((derivedSectionsPresheaf X).map i).app (DerivedCategory.Q.obj I) =
      @inv _ _ _ _
        ((Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj U)).app I)
        (derivedSectionsUnit_isIso X U I) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex ((sectionsPresheaf X).map i)
            (ComplexShape.up ℤ)).app I) ≫
        (Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj V)).app I := by
  letI := derivedSectionsUnit_isIso X U I
  apply (cancel_epi
    ((Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj U)).app I)).mp
  simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using
    derivedSectionsPresheaf_map_unit X i I

/-- The ordinary sections complexes of one common input complex. -/
def sectionsComplexPresheaf (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) :
    (Opens X.carrier)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  (((RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor X.opensRingedSite
    ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).asFunctor

/-- The model-to-derived unit is natural in the open subset. -/
def sectionsComplexUnit (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ) :
    sectionsComplexPresheaf X I ⋙ DerivedCategory.Q ⟶
      derivedSectionsPresheaf X ⋙
        (evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).obj
          (DerivedCategory.Q.obj I) where
  app U := (Functor.RightDerived.Cochain.unit ((sectionsPresheaf X).obj U)).app I
  naturality _ _ i := (derivedSectionsPresheaf_map_unit X i I).symm

/-- The unit is a presheaf isomorphism on a common K-injective model. -/
def sectionsComplexIso (X : RingedSpace.{u}) (I : CochainComplex X.Modules ℤ)
    [I.IsKInjective] :
    sectionsComplexPresheaf X I ⋙ DerivedCategory.Q ≅
      derivedSectionsPresheaf X ⋙
        (evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).obj
          (DerivedCategory.Q.obj I) := by
  letI : ∀ U, IsIso ((sectionsComplexUnit X I).app U) :=
    fun U ↦ derivedSectionsUnit_isIso X U I
  letI := NatIso.isIso_of_isIso_app (sectionsComplexUnit X I)
  exact asIso (sectionsComplexUnit X I)

/-- Evaluation of ordinary cohomology commutes with restrictions in the open
variable, using the natural-transformation formula for exact homology. -/
def sectionsComplexHomologyIso (X : RingedSpace.{u})
    (I : CochainComplex X.Modules ℤ) (q : ℤ) :
    (((RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor X.opensRingedSite
      ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology q ≅
      sectionsComplexPresheaf X I ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) q := by
  let C := ((RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor X.opensRingedSite
    ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let E := evaluation (Opens X.carrier)ᵒᵖ AddCommGrpCat.{u}
  letI (U : (Opens X.carrier)ᵒᵖ) : (E.obj U).PreservesHomology :=
    Functor.preservesHomologyOfExact (E.obj U)
  refine NatIso.ofComponents (fun U ↦ ((C.sc q).mapHomologyIso (E.obj U)).symm) ?_
  intro U V i
  change (E.map i).app (C.sc q).homology ≫ ((C.sc q).mapHomologyIso (E.obj V)).inv = _
  rw [NatTrans.app_homology (E.map i) (C.sc q)]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The definition of native hypercohomology and its restrictions agrees with
homology of the derived additive-sections presheaf. -/
def nativeOpenHypercohomologyPresheafIso (X : RingedSpace.{u}) (K : ModuleDerived X)
    (q : ℤ) :
    nativeOpenHypercohomologyPresheaf X K q ≅
      derivedSectionsPresheaf X ⋙
        (evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).obj K ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} q := by
  let E := (evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).obj K ⋙
    DerivedCategory.homologyFunctor AddCommGrpCat.{u} q
  exact ((nativeDerivedSectionsPresheaf X ⋙ E).isoCopyObj
      (fun U ↦ moduleOpenHypercohomology X U.unop K q)
      (nativeOpenHypercohomologyIso X K q)).symm ≪≫
    Functor.isoWhiskerRight
      ((derivedSectionsPresheaf X).isoCopyObj
        (fun U ↦ nativeDerivedSectionsFunctor X U.unop)
        (fun U ↦ (nativeDerivedSectionsIso X U).symm)).symm E

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology presheaf is canonically the presheaf of native open
hypercohomology. Naturality comes from ordinary restrictions on a single common
K-injective complex, not from unrelated objectwise existence statements. -/
def cohomologyPresheafOpenIso (X : RingedSpace.{u}) (K : ModuleDerived X) (q : ℤ) :
    RingedSite.Hom.ModuleDerived.cohomologyPresheaf X.opensRingedSite K q ≅
      nativeOpenHypercohomologyPresheaf X K q := by
  letI : IsGrothendieckAbelian.{u} (RingedSite.ModuleCat.{u} X.opensRingedSite) :=
    RingedSpace.Modules.isGrothendieckAbelian X
  let F := RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor X.opensRingedSite
  letI : F.Additive :=
    RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor_additive X.opensRingedSite
  letI : Functor.HasRightDerivedFunctor (Functor.RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    RingedSite.Hom.ModuleDerived.underlyingPresheafFunctor_hasRightDerived X.opensRingedSite
  let P : CochainComplex X.Modules ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj P
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  let H := DerivedCategory.homologyFunctor ((Opens X.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u}) q
  exact H.mapIso ((Functor.KInjectiveModel.totalRightDerivedIso.{u} F).app K).symm ≪≫
    H.mapIso ((Functor.KInjectiveModel.fac F).app P) ≪≫
    (DerivedCategory.homologyFunctorFactors _ q).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≪≫
    sectionsComplexHomologyIso X I q ≪≫
    Functor.isoWhiskerLeft (sectionsComplexPresheaf X I)
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} q).symm ≪≫
    Functor.isoWhiskerRight (sectionsComplexIso X I)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (derivedSectionsPresheaf X)
        ((evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).mapIso
          (Functor.KInjectiveModel.inputAugmentationIso P).symm))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) ≪≫
    (nativeOpenHypercohomologyPresheafIso X K q).symm

/-- The specified open-hypercohomology comparison for the inverse-image presheaf,
including restriction along every inclusion of target opens. -/
def preimageOpenHypercohomologyIso (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    preimagePresheaf f K q ≅
      (Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q :=
  Functor.isoWhiskerLeft (Opens.map f.hom.base).op (cohomologyPresheafOpenIso X K q)

/-- The comparison square uses the native hypercohomology restriction, obtained
from derived sections between the two inverse-image opens. -/
theorem preimageOpenHypercohomologyIso_restriction
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (preimagePresheaf f K q).map (homOfLE i).op ≫
        (preimageOpenHypercohomologyIso f K q).hom.app (op U) =
      (preimageOpenHypercohomologyIso f K q).hom.app (op V) ≫
        (nativeOpenHypercohomologyPresheaf X K q).map
          ((Opens.map f.hom.base).op.map (homOfLE i).op) :=
  (preimageOpenHypercohomologyIso f K q).hom.naturality (homOfLE i).op

/-- The native comparison commutes with two successive open restrictions. -/
theorem preimageOpenHypercohomologyIso_restriction_comp
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V W : Opens Y.carrier} (i : V ≤ U) (j : W ≤ V) :
    (preimagePresheaf f K q).map (homOfLE i).op ≫
        (preimagePresheaf f K q).map (homOfLE j).op ≫
          (preimageOpenHypercohomologyIso f K q).hom.app (op W) =
      (preimageOpenHypercohomologyIso f K q).hom.app (op U) ≫
        (nativeOpenHypercohomologyPresheaf X K q).map
          ((Opens.map f.hom.base).op.map (homOfLE i).op) ≫
        (nativeOpenHypercohomologyPresheaf X K q).map
          ((Opens.map f.hom.base).op.map (homOfLE j).op) := by
  calc
    _ = (preimageOpenHypercohomologyIso f K q).hom.app (op U) ≫
        ((Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q).map
          (homOfLE i).op ≫
        ((Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q).map
          (homOfLE j).op := by
      simpa only [Functor.map_comp, Category.assoc] using
        (preimageOpenHypercohomologyIso f K q).hom.naturality
          ((homOfLE i).op ≫ (homOfLE j).op)
    _ = _ := rfl

/-- Identity restriction is the identity square for the native comparison. -/
theorem preimageOpenHypercohomologyIso_restriction_id
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (U : Opens Y.carrier) :
    (preimagePresheaf f K q).map (𝟙 (op U)) ≫
        (preimageOpenHypercohomologyIso f K q).hom.app (op U) =
      (preimageOpenHypercohomologyIso f K q).hom.app (op U) ≫
        (nativeOpenHypercohomologyPresheaf X K q).map
          ((Opens.map f.hom.base).op.map (𝟙 (op U))) :=
  (preimageOpenHypercohomologyIso f K q).hom.naturality (𝟙 (op U))

end NativeOpenComparison

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the specified derived module-presheaf model on an open.
Exact evaluation commutes with the source K-injective construction; uniqueness
then identifies it with the existing total right-derived sections functor. -/
def moduleCohomologyAtOpenIso (X : RingedSpace.{u}) (K : ModuleDerived X)
    (q : ℤ) (U : Opens X.carrier) :
    (RingedSite.Hom.ModuleDerived.moduleCohomologyPresheaf X.opensRingedSite K q).obj (op U) ≅
      (DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) q).obj
        ((moduleDerivedSectionsAtOpen X U).obj K) := by
  letI := HasDerivedCategory.standard (PresheafOfModules.{u} X.ringCatSheaf.obj)
  let E := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  let F := SheafOfModules.forget X.ringCatSheaf
  exact (RingedSite.Hom.modulePushforwardDerived.exactDerivedHomologyIso E
      ((Functor.KInjectiveModel.derived F).obj K) q).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (((Functor.KInjectiveModel.postcomposeIso F E) ≪≫
        Functor.KInjectiveModel.totalRightDerivedIso (F ⋙ E)).app K)

section ModuleNativeRestriction

set_option backward.isDefEq.respectTransparency false

/-- Restriction on the module-valued sections of a sheaf, before deriving. -/
def moduleSectionsOpenRestriction (X : RingedSpace.{u})
    {U V : Opens X.carrier} (i : U ≤ V) :
    moduleSectionsEvaluationFunctor X V ⟶ moduleSectionsEvaluationFunctor X U ⋙
      ModuleCat.restrictScalars (X.presheaf.map (homOfLE i).op).hom where
  app M := M.val.map (homOfLE i).op
  naturality _ _ a := (a.val.naturality (homOfLE i).op).symm

/-- Restrict one common K-injective sections complex. The two native derived
units and the exact scalar-restriction factorization transport this map; no
cohomology comparison is used to define it. -/
def moduleNativeDerivedSectionsRestriction (X : RingedSpace.{u})
    (K : ModuleDerived X) {U V : Opens X.carrier} (i : U ≤ V) :
    (moduleDerivedSectionsAtOpen X V).obj K ⟶
      (ModuleCat.derivedRestrictionOfScalars (X.presheaf.map (homOfLE i).op).hom).obj
        ((moduleDerivedSectionsAtOpen X U).obj K) := by
  let P : CochainComplex X.Modules ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} X.Modules).obj P
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  let e := Functor.KInjectiveModel.inputAugmentationIso.{u} P
  let S := ModuleCat.restrictScalars (X.presheaf.map (homOfLE i).op).hom
  let F := moduleSectionsEvaluationFunctor X U
  let c := (Functor.mapHomologicalComplexCompIso (F := F) (G := S)
    (Iso.refl _) (ComplexShape.up ℤ)).symm
  letI := moduleSectionsAtOpenDerivedUnit_isIso X V I
  exact (moduleDerivedSectionsAtOpen X V).map e.hom ≫
    inv ((moduleSectionsAtOpenDerivedUnit X V).app I) ≫
    DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex (moduleSectionsOpenRestriction X i)
        (ComplexShape.up ℤ)).app I) ≫
    DerivedCategory.Q.map (c.hom.app I) ≫
    S.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
    S.mapDerivedCategory.map ((moduleSectionsAtOpenDerivedUnit X U).app I) ≫
    S.mapDerivedCategory.map ((moduleDerivedSectionsAtOpen X U).map e.inv)

/-- Homology of the independently defined native semilinear derived restriction. -/
def moduleNativeCohomologyRestriction (X : RingedSpace.{u})
    (K : ModuleDerived X) (q : ℤ) {U V : Opens X.carrier} (i : U ≤ V) :
    (DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X V)) q).obj
        ((moduleDerivedSectionsAtOpen X V).obj K) ⟶
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE i).op).hom).obj
        ((DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) q).obj
          ((moduleDerivedSectionsAtOpen X U).obj K)) :=
  (DerivedCategory.homologyFunctor _ q).map (moduleNativeDerivedSectionsRestriction X K i) ≫
    (RingedSite.Hom.modulePushforwardDerived.exactDerivedHomologyIso
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE i).op).hom)
      ((moduleDerivedSectionsAtOpen X U).obj K) q).hom

/-- The module comparison respects restriction between different open subsets. -/
theorem moduleCohomologyAtOpenIso_restriction (X : RingedSpace.{u})
    (K : ModuleDerived X) (q : ℤ) {U V : Opens X.carrier} (i : U ≤ V) :
    (RingedSite.Hom.ModuleDerived.moduleCohomologyPresheaf X.opensRingedSite K q).map
        (homOfLE i).op ≫
      (ModuleCat.restrictScalars (X.presheaf.map (homOfLE i).op).hom).map
        (moduleCohomologyAtOpenIso X K q U).hom =
    (moduleCohomologyAtOpenIso X K q V).hom ≫ moduleNativeCohomologyRestriction X K q i := by
  sorry

/-- Forgetting the native module restriction recovers the existing additive restriction. -/
theorem moduleNativeCohomologyRestriction_forget (X : RingedSpace.{u})
    (K : ModuleDerived X) (q : ℤ) {U V : Opens X.carrier} (i : U ≤ V) :
    (forget₂ (ModuleCat (sectionsRingOnOpen X V)) AddCommGrpCat.{u}).map
      (moduleNativeCohomologyRestriction X K q i) =
      (nativeOpenHypercohomologyPresheaf X K q).map (homOfLE i).op := by
  sorry

/-- Identity and nested restriction laws, stated on the underlying elements so
that the canonical identity/composition scalar transports are implicit. -/
theorem moduleNativeCohomologyRestriction_id (X : RingedSpace.{u})
    (K : ModuleDerived X) (q : ℤ) (U : Opens X.carrier)
    (x : (DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) q).obj
      ((moduleDerivedSectionsAtOpen X U).obj K)) :
    moduleNativeCohomologyRestriction X K q (le_refl U) x = x := by
  exact congrArg (fun a ↦ a x) ((moduleNativeCohomologyRestriction_forget X K q
    (le_refl U)).trans (nativeOpenHypercohomologyPresheaf_restriction_id X K q U))

theorem moduleNativeCohomologyRestriction_comp (X : RingedSpace.{u})
    (K : ModuleDerived X) (q : ℤ) {U V W : Opens X.carrier}
    (i : V ≤ U) (j : W ≤ V)
    (x : (DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) q).obj
      ((moduleDerivedSectionsAtOpen X U).obj K)) :
    moduleNativeCohomologyRestriction X K q (j.trans i) x =
      moduleNativeCohomologyRestriction X K q j
        (moduleNativeCohomologyRestriction X K q i x) := by
  have h := nativeOpenHypercohomologyPresheaf_restriction_comp X K q i j
  rw [← moduleNativeCohomologyRestriction_forget X K q (j.trans i),
    ← moduleNativeCohomologyRestriction_forget X K q i,
    ← moduleNativeCohomologyRestriction_forget X K q j] at h
  exact congrArg (fun a ↦ a x) h

end ModuleNativeRestriction

/-- The specified open comparison retains the section-ring action from `f`.
Both directions are inherited from exact evaluation of the actual source model. -/
def preimageModulePresheafOpenIso
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (V : Opens Y.carrier) :
    (preimageModulePresheaf f K q).obj (op V) ≅
      (moduleSectionsRestrictionFunctor f V).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X (preimageOpen f V))) q).obj
          ((moduleDerivedSectionsAtOpen X (preimageOpen f V)).obj K)) :=
  (moduleSectionsRestrictionFunctor f V).mapIso
    (moduleCohomologyAtOpenIso X K q (preimageOpen f V))

section PreimageModuleNativeRestriction

set_option backward.isDefEq.respectTransparency false

/-- The structure-sheaf morphism commutes with restrictions between opens. -/
theorem preimageSectionsRingRestriction_square (f : X ⟶ Y)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (X.presheaf.map ((Opens.map f.hom.base).map (homOfLE i)).op).hom.comp
        (sectionsMapOnOpen f V).hom =
      (sectionsMapOnOpen f U).hom.comp (Y.presheaf.map (homOfLE i).op).hom := by
  exact congrArg CommRingCat.Hom.hom (f.hom.c.naturality (homOfLE i).op).symm

/-- Restrict native inverse-image hypercohomology, transporting scalars through
exactly the commuting square of structure rings. -/
def preimageModuleNativeCohomologyRestriction
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (moduleSectionsRestrictionFunctor f V).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X (preimageOpen f V))) q).obj
          ((moduleDerivedSectionsAtOpen X (preimageOpen f V)).obj K)) ⟶
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE i).op).hom).obj
        ((moduleSectionsRestrictionFunctor f U).obj
          ((DerivedCategory.homologyFunctor
            (ModuleCat (sectionsRingOnOpen X (preimageOpen f U))) q).obj
            ((moduleDerivedSectionsAtOpen X (preimageOpen f U)).obj K))) := by
  let r := (X.presheaf.map ((Opens.map f.hom.base).map (homOfLE i)).op).hom
  let a := (sectionsMapOnOpen f V).hom
  let b := (sectionsMapOnOpen f U).hom
  let t := (Y.presheaf.map (homOfLE i).op).hom
  let H := (DerivedCategory.homologyFunctor
    (ModuleCat (sectionsRingOnOpen X (preimageOpen f U))) q).obj
      ((moduleDerivedSectionsAtOpen X (preimageOpen f U)).obj K)
  exact (ModuleCat.restrictScalars a).map
      (moduleNativeCohomologyRestriction X K q (leOfHom ((Opens.map f.hom.base).map
        (homOfLE i)))) ≫
    (ModuleCat.restrictScalarsComp' a r (r.comp a) rfl).inv.app H ≫
    (ModuleCat.restrictScalarsComp' t b (r.comp a)
      (preimageSectionsRingRestriction_square f i)).hom.app H

/-- The inverse-image open comparison is semilinearly natural in the target open. -/
theorem preimageModulePresheafOpenIso_restriction
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (preimageModulePresheaf f K q).map (homOfLE i).op ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE i).op).hom).map
        (preimageModulePresheafOpenIso f K q U).hom =
      (preimageModulePresheafOpenIso f K q V).hom ≫
        preimageModuleNativeCohomologyRestriction f K q i := by
  sorry

/-- Forgetting scalars recovers the already specified inverse-image additive restriction. -/
theorem preimageModuleNativeCohomologyRestriction_forget
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (forget₂ (ModuleCat (sectionsRingOnOpen Y V)) AddCommGrpCat.{u}).map
        (preimageModuleNativeCohomologyRestriction f K q i) =
      (nativeOpenHypercohomologyPresheaf X K q).map
        ((Opens.map f.hom.base).op.map (homOfLE i).op) := by
  change (forget₂ (ModuleCat (sectionsRingOnOpen X (preimageOpen f V)))
    AddCommGrpCat.{u}).map
      (moduleNativeCohomologyRestriction X K q
        (leOfHom ((Opens.map f.hom.base).map (homOfLE i)))) = _
  exact moduleNativeCohomologyRestriction_forget X K q
    (leOfHom ((Opens.map f.hom.base).map (homOfLE i)))

/-- Identity and composition below are laws for inclusions of opens. -/
theorem preimageModuleNativeCohomologyRestriction_id
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (U : Opens Y.carrier)
    (x : (moduleSectionsRestrictionFunctor f U).obj
      ((DerivedCategory.homologyFunctor
        (ModuleCat (sectionsRingOnOpen X (preimageOpen f U))) q).obj
        ((moduleDerivedSectionsAtOpen X (preimageOpen f U)).obj K))) :
    preimageModuleNativeCohomologyRestriction f K q (le_refl U) x = x := by
  have h := (preimageModuleNativeCohomologyRestriction_forget f K q (le_refl U)).trans
    (((Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q).map_id (op U))
  exact congrArg (fun a ↦ a x) h

theorem preimageModuleNativeCohomologyRestriction_comp
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V W : Opens Y.carrier} (i : V ≤ U) (j : W ≤ V)
    (x : (moduleSectionsRestrictionFunctor f U).obj
      ((DerivedCategory.homologyFunctor
        (ModuleCat (sectionsRingOnOpen X (preimageOpen f U))) q).obj
        ((moduleDerivedSectionsAtOpen X (preimageOpen f U)).obj K))) :
    preimageModuleNativeCohomologyRestriction f K q (j.trans i) x =
      preimageModuleNativeCohomologyRestriction f K q j
        (preimageModuleNativeCohomologyRestriction f K q i x) := by
  have h := ((Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q).map_comp
    (homOfLE i).op (homOfLE j).op
  dsimp only [Functor.comp_map] at h
  change (nativeOpenHypercohomologyPresheaf X K q).map
      ((Opens.map f.hom.base).op.map (homOfLE (j.trans i)).op) = _ at h
  rw [← preimageModuleNativeCohomologyRestriction_forget f K q (j.trans i),
    ← preimageModuleNativeCohomologyRestriction_forget f K q i,
    ← preimageModuleNativeCohomologyRestriction_forget f K q j] at h
  exact congrArg (fun a ↦ a x) h

end PreimageModuleNativeRestriction

/-- The module-valued cohomology presheaf really evaluates to open hypercohomology,
with scalars restricted along `𝒪_Y(V) → 𝒪_X(f⁻¹(V))`. -/
@[stacks 0D5X "module-valued preimage cohomology over an open"]
theorem preimageModulePresheaf_obj_isomorphic_openHypercohomology
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (V : Opens Y.carrier) :
    IsIsomorphic ((preimageModulePresheaf f K q).obj (op V))
      ((moduleSectionsRestrictionFunctor f V).obj
        ((DerivedCategory.homologyFunctor
          (ModuleCat (sectionsRingOnOpen X (preimageOpen f V))) q).obj
          ((moduleDerivedSectionsAtOpen X (preimageOpen f V)).obj K))) :=
  ⟨preimageModulePresheafOpenIso f K q V⟩

/-- Stacks 0D5X in `𝒪_Y`-modules, including arbitrary unbounded derived modules. -/
@[stacks 0D5X "module-valued sheafification of preimage cohomology"]
theorem moduleSheafification_isomorphic_pushforwardCohomology
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
        (preimageModulePresheaf f K q))
      (RingedSite.Hom.ModuleDerived.cohomologySheaf Y.opensRingedSite
        ((moduleDerivedPushforward f).obj K) q) := by
  exact RingedSite.Hom.modulePushforwardDerived.moduleCohomologySheafification_isomorphic
    (opensRingedSiteHom f) K q

/-- Stacks 01E4 for a coefficient module: the sheafification is an isomorphism of
`𝒪_Y`-modules with the ordinary higher direct image, using the canonical module-presheaf owner. -/
@[stacks 01E4 "module-valued higher direct image from the cohomology presheaf"]
theorem moduleSheafification_isomorphic_higherDirectImage
    (f : X ⟶ Y) (F : X.Modules) (i : ℕ) :
    IsIsomorphic
      ((RingedSite.Hom.HigherDirectImage.Presheaf.sheafifiedCohomologyFunctor
        (opensRingedSiteHom f) i).obj F)
      (RingedSpace.Hom.higherDirectImageModule f F i) := by
  exact ⟨RingedSite.Hom.HigherDirectImage.Presheaf.objIso (opensRingedSiteHom f) F i⟩

/-- The objectwise cohomology presheaf of the derived pushforward. -/
@[stacks 0D5X "derived-pushforward cohomology presheaf"]
abbrev pushforwardPresheaf (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    (Opens Y.carrier)ᵒᵖ ⥤ AddCommGrpCat.{u} := by
  letI : IsGrothendieckAbelian.{u} (RingedSite.ModuleCat.{u} Y.opensRingedSite) :=
    RingedSpace.Modules.isGrothendieckAbelian Y
  exact RingedSite.Hom.ModuleDerived.cohomologyPresheaf Y.opensRingedSite
    ((moduleDerivedPushforward f).obj K) q

/-- The forward opens-site Leray map is defined without a choice of inverse. -/
def preimagePushforwardComparison (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    preimagePresheaf f K q ⟶ pushforwardPresheaf f K q :=
  RingedSite.Hom.modulePushforwardDerived.cohomologyPresheafComparison
    (opensRingedSiteHom f) K q

/-- The specified Leray comparison on the opens site.  This is an isomorphism
of presheaves, so it includes compatibility with all open inclusions. -/
def preimagePushforwardIso (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    preimagePresheaf f K q ≅ pushforwardPresheaf f K q :=
  RingedSite.Hom.modulePushforwardDerived.cohomologyPresheafIso (opensRingedSiteHom f) K q

/-- The established Leray isomorphism has this actual augmentation as its forward map. -/
@[simp]
theorem preimagePushforwardIso_hom (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    (preimagePushforwardIso f K q).hom = preimagePushforwardComparison f K q := rfl

/-- The derived-pushforward cohomology presheaf agrees with the presheaf of
native hypercohomology on inverse-image opens. -/
def pushforwardOpenHypercohomologyIso (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    pushforwardPresheaf f K q ≅
      (Opens.map f.hom.base).op ⋙ nativeOpenHypercohomologyPresheaf X K q :=
  (preimagePushforwardIso f K q).symm ≪≫ preimageOpenHypercohomologyIso f K q

/-- The pushforward/native comparison respects open inclusions. -/
theorem pushforwardOpenHypercohomologyIso_restriction
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (pushforwardPresheaf f K q).map (homOfLE i).op ≫
        (pushforwardOpenHypercohomologyIso f K q).hom.app (op U) =
      (pushforwardOpenHypercohomologyIso f K q).hom.app (op V) ≫
        (nativeOpenHypercohomologyPresheaf X K q).map
          ((Opens.map f.hom.base).op.map (homOfLE i).op) :=
  (pushforwardOpenHypercohomologyIso f K q).hom.naturality (homOfLE i).op

/-- The comparison commutes with restriction from `V` to `U`. -/
theorem preimagePushforwardIso_restriction
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V : Opens Y.carrier} (i : U ≤ V) :
    (preimagePresheaf f K q).map (homOfLE i).op ≫
        (preimagePushforwardIso f K q).hom.app (op U) =
      (preimagePushforwardIso f K q).hom.app (op V) ≫
        (pushforwardPresheaf f K q).map (homOfLE i).op :=
  (preimagePushforwardIso f K q).hom.naturality (homOfLE i).op

/-- Restricting along `W ⊆ V ⊆ U` gives the same comparison square. -/
theorem preimagePushforwardIso_restriction_comp
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ)
    {U V W : Opens Y.carrier} (i : V ≤ U) (j : W ≤ V) :
    (preimagePresheaf f K q).map (homOfLE i).op ≫
        (preimagePresheaf f K q).map (homOfLE j).op ≫
          (preimagePushforwardIso f K q).hom.app (op W) =
      (preimagePushforwardIso f K q).hom.app (op U) ≫
        (pushforwardPresheaf f K q).map (homOfLE i).op ≫
          (pushforwardPresheaf f K q).map (homOfLE j).op := by
  simpa only [Functor.map_comp, Category.assoc] using
    (preimagePushforwardIso f K q).hom.naturality
      ((homOfLE i).op ≫ (homOfLE j).op)

/-- Identity restriction is a specialization of open-inclusion naturality. -/
theorem preimagePushforwardIso_restriction_id
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (U : Opens Y.carrier) :
    (preimagePresheaf f K q).map (𝟙 (op U)) ≫
        (preimagePushforwardIso f K q).hom.app (op U) =
      (preimagePushforwardIso f K q).hom.app (op U) ≫
        (pushforwardPresheaf f K q).map (𝟙 (op U)) :=
  (preimagePushforwardIso f K q).hom.naturality (𝟙 (op U))

/-- Restricting the cohomology presheaf of `K` along `f` gives the cohomology presheaf of its
derived pushforward. -/
@[stacks 0D5X "preimage and pushforward cohomology presheaves"]
theorem preimagePresheaf_isomorphic_pushforward (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic (preimagePresheaf f K q) (pushforwardPresheaf f K q) :=
  ⟨preimagePushforwardIso f K q⟩

/-- Stacks 0D5X: sheafifying the preimage cohomology presheaf gives the underlying additive
cohomology sheaf of the derived pushforward. -/
@[stacks 0D5X "sheafification of preimage cohomology"]
theorem sheafification_isomorphic_pushforwardCohomology
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) :
    IsIsomorphic
      ((presheafToSheaf (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}).obj
        (preimagePresheaf f K q))
      (RingedSite.Hom.ModuleDerived.underlyingCohomologySheaf Y.opensRingedSite
        ((moduleDerivedPushforward f).obj K) q) :=
  RingedSite.Hom.modulePushforwardDerived.sheafification_cohomologyPresheaf_isomorphic
    (opensRingedSiteHom f) K q

/-- Evaluation of the preimage cohomology presheaf over `V` agrees with hypercohomology over the
inverse-image open, after forgetting its natural section-ring module structure. -/
@[stacks 0D5X "preimage cohomology over an open"]
theorem preimagePresheaf_obj_isomorphic_openHypercohomology
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (V : Opens Y.carrier) :
    IsIsomorphic ((preimagePresheaf f K q).obj (op V))
      (moduleOpenHypercohomology X (preimageOpen f V) K q) := by
  exact ⟨(preimageOpenHypercohomologyIso f K q).app (op V)⟩

/-- Evaluation of the derived-pushforward cohomology presheaf over `V` agrees with
hypercohomology over its inverse image. -/
@[stacks 0D5X "pushforward cohomology over an open"]
theorem pushforwardPresheaf_obj_isomorphic_openHypercohomology
    (f : X ⟶ Y) (K : ModuleDerived X) (q : ℤ) (V : Opens Y.carrier) :
    IsIsomorphic ((pushforwardPresheaf f K q).obj (op V))
      (moduleOpenHypercohomology X (preimageOpen f V) K q) := by
  exact ⟨(pushforwardOpenHypercohomologyIso f K q).app (op V)⟩

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.Cohomology

end
