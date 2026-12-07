module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import ReasLib.CategoryTheory.Functor.Derived.CohomologyComparison
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Derived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Restriction
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of Derived Modules on Ringed Sites

The underlying presheaf of a module sheaf is only left exact, so its action on an arbitrary
derived module is modeled by a total right derived functor.  This file owns that functor and the
resulting cohomology presheaves, separately from the ordinary cohomology sheaves in the module
category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived

-- Local instance justification (defeq pin): generic derived-presheaf and homology APIs must align with the canonical RingedSite.Hom.ModuleDerived presentation.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

variable (X : RingedSite.{u, v, w})

/-- Forget a module sheaf on `X` to its underlying sheaf of additive groups. -/
@[stacks 0BKV "underlying additive sheaf of a ringed-site module"]
abbrev underlyingSheafFunctor
    (X : RingedSite.{u, v, w}) :
    ModuleCat.{z} X ⥤ Sheaf X.siteTopology AddCommGrpCat.{z} :=
  SheafOfModules.toSheaf X.structureSheaf

/-- Finite colimits of underlying additive sheaves are computed by the
reflective sheafification construction. This proof fixes the exactness witness
without using the legacy admitted finite-colimit instance. -/
theorem underlyingSheafFunctor_preservesFiniteColimits
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    PreservesFiniteColimits (underlyingSheafFunctor.{z} X) := by
  let F := SheafOfModules.forget.{z} X.structureSheaf
  let S := PresheafOfModules.sheafification.{z} (𝟙 X.structureSheaf.obj)
  let U := underlyingSheafFunctor.{z} X
  let e : F ⋙ S ≅ 𝟭 (ModuleCat.{z} X) :=
    Functor.isoWhiskerRight
      ((Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F
        (PresheafOfModules.Restriction.idIso X.structureSheaf.obj)) S ≪≫
      asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 X.structureSheaf.obj)).counit
  letI : PreservesFiniteColimits (S ⋙ U) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 X.structureSheaf.obj)).symm
  constructor
  intro J _ _
  constructor
  intro D
  let hc := colimit.isColimit (D ⋙ F)
  letI : PreservesColimit ((D ⋙ F) ⋙ S) U :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves S hc) (isColimitOfPreserves (S ⋙ U) hc)
  let E : D ≅ (D ⋙ F) ⋙ S :=
    (Functor.rightUnitor D).symm ≪≫ Functor.isoWhiskerLeft D e.symm ≪≫
      (Functor.associator D F S).symm
  exact preservesColimit_of_iso_diagram U E.symm

/-- Forget a module sheaf on `X` to its underlying additive presheaf. -/
@[stacks 0BKV "underlying additive presheaf of a ringed-site module"]
abbrev underlyingPresheafFunctor
    (X : RingedSite.{u, v, w}) :
    ModuleCat.{z} X ⥤ (X.carrierᵒᵖ ⥤ AddCommGrpCat.{z}) :=
  underlyingSheafFunctor X ⋙
    sheafToPresheaf X.siteTopology AddCommGrpCat.{z}

/-- The underlying-additive-presheaf functor is additive. -/
@[stacks 0BKV "additivity of the underlying additive presheaf functor"]
theorem underlyingPresheafFunctor_additive :
    (underlyingPresheafFunctor X).Additive := inferInstance

/-- A Grothendieck-abelian module category supplies the total right-derived
underlying-presheaf functor. -/
@[stacks 0BKV "existence of the derived underlying additive presheaf"]
theorem underlyingPresheafFunctor_hasRightDerived
    [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
    (@Functor.RightDerived.Cochain.toDerived
      (ModuleCat.{z} X) (X.carrierᵒᵖ ⥤ AddCommGrpCat.{z})
      inferInstance inferInstance inferInstance inferInstance inferInstance
      (underlyingPresheafFunctor X) (underlyingPresheafFunctor_additive X)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso (ModuleCat.{z} X) (ComplexShape.up ℤ)) := by
  exact Functor.RightDerived.Cochain.hasDerived (underlyingPresheafFunctor X)

/-- The total right derived underlying-presheaf functor on derived modules over `X`. -/
@[stacks 0BKV "derived underlying additive presheaf"]
noncomputable abbrev underlyingPresheafDerived
    [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] :
  RingedSite.Hom.ModuleDerived.{z} X ⥤
      DerivedCategory (X.carrierᵒᵖ ⥤ AddCommGrpCat.{z}) :=
  @Functor.RightDerived.Cochain.functor
    (ModuleCat.{z} X) (X.carrierᵒᵖ ⥤ AddCommGrpCat.{z})
    inferInstance inferInstance (RingedSite.Hom.moduleCat_hasDerivedCategory X)
    inferInstance inferInstance inferInstance
    (underlyingPresheafFunctor X) (underlyingPresheafFunctor_additive X)
    (underlyingPresheafFunctor_hasRightDerived X)

/-- The additive presheaf `U ↦ H^q(U, K)` associated to a derived module `K` on `X`. -/
@[stacks 0BKV "objectwise cohomology presheaf of a derived module"]
abbrev cohomologyPresheaf [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    X.carrierᵒᵖ ⥤ AddCommGrpCat.{z} :=
  (DerivedCategory.homologyFunctor (X.carrierᵒᵖ ⥤ AddCommGrpCat.{z}) q).obj
    ((underlyingPresheafDerived X).obj K)

/-- The module-valued cohomology presheaf functor.  Derive the inclusion of module
sheaves into module presheaves before taking homology; the inclusion is not exact.
The target uses the standard derived category, as in `PresheafOfModules.hasDerivedCategory`.
Use the constructed K-injective model directly, rather than selecting a functor from an
existence proposition. -/
@[stacks 0BKV "module-valued cohomology presheaf functor"]
abbrev moduleCohomologyPresheafFunctor [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)] (q : ℤ) :
    RingedSite.Hom.ModuleDerived.{z} X ⥤ PresheafOfModules.{z} X.structureSheaf.obj := by
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} X.structureSheaf.obj)
  exact Functor.KInjectiveModel.derived (SheafOfModules.forget.{z} X.structureSheaf) ⋙
    DerivedCategory.homologyFunctor (PresheafOfModules.{z} X.structureSheaf.obj) q

/-- `U ↦ H^q(U, K)`, retaining the module action of `𝒪_X(U)` and restriction maps. -/
@[stacks 0BKV "module-valued cohomology presheaf"]
abbrev moduleCohomologyPresheaf [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    PresheafOfModules.{z} X.structureSheaf.obj :=
  (moduleCohomologyPresheafFunctor X q).obj K

/-- The additive cohomology presheaf is the underlying presheaf of the module-valued one. -/
@[stacks 0BKV "forgetting the cohomology-presheaf module structure"]
theorem moduleCohomologyPresheaf_forget_isomorphic [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.toPresheaf X.structureSheaf.obj).obj
        (moduleCohomologyPresheaf X K q))
      (cohomologyPresheaf X K q) := by
  -- Match the standard target model used by `moduleCohomologyPresheafFunctor`.
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} X.structureSheaf.obj)
  let F := SheafOfModules.forget.{z} X.structureSheaf
  let G := PresheafOfModules.toPresheaf.{z} X.structureSheaf.obj
  let P : CochainComplex (ModuleCat.{z} X) ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement
    (ModuleCat.{z} X)).obj P
  have hDerived : (underlyingPresheafDerived X).IsRightDerivedFunctor
      (Functor.RightDerived.Cochain.unit (underlyingPresheafFunctor X))
      (HomologicalComplex.quasiIso (ModuleCat.{z} X) (ComplexShape.up ℤ)) :=
    Functor.RightDerived.Cochain.isRightDerived (underlyingPresheafFunctor X)
  -- Compare the specified total-derived model by its proved universal property.
  let e := @Functor.KInjectiveModel.isoOfModel _ _ _ _ _ _ _ _ _
    (underlyingPresheafFunctor X) _ (underlyingPresheafDerived X)
    (Functor.RightDerived.Cochain.unit (underlyingPresheafFunctor X)) hDerived
  change IsIsomorphic
    (G.obj ((DerivedCategory.homologyFunctor _ q).obj
      ((Functor.KInjectiveModel.derived F).obj (DerivedCategory.Q.obj P))))
    ((DerivedCategory.homologyFunctor _ q).obj
      ((underlyingPresheafDerived X).obj (DerivedCategory.Q.obj P)))
  exact ⟨G.mapIso ((DerivedCategory.homologyFunctor _ q).mapIso
      ((Functor.KInjectiveModel.fac F).app P)) ≪≫
    G.mapIso ((DerivedCategory.homologyFunctorFactors _ q).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).mapHomologyIso G q).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℤ)).app I) ≪≫
    ((DerivedCategory.homologyFunctorFactors _ q).app
      (((underlyingPresheafFunctor X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((Functor.KInjectiveModel.fac (underlyingPresheafFunctor X)).app P).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso (e.app (DerivedCategory.Q.obj P))⟩

/-- The degree-`q` cohomology module sheaf of a derived module `K` on `X`. -/
@[stacks 0BKV "cohomology sheaf of a derived module"]
abbrev cohomologySheaf
    [UnivLE.{max u v, z}]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) : ModuleCat.{z} X :=
  (@DerivedCategory.homologyFunctor
    (ModuleCat.{z} X) inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory X) q).obj K

/-- The morphism on degree-`q` cohomology module sheaves induced by `f : K ⟶ L`. -/
@[stacks 0BKV "morphism on cohomology sheaves"]
abbrev cohomologySheafMap (q : ℤ)
    [UnivLE.{max u v, z}]
    {K L : RingedSite.Hom.ModuleDerived.{z} X} (f : K ⟶ L) :
    cohomologySheaf X K q ⟶ cohomologySheaf X L q :=
  (@DerivedCategory.homologyFunctor
    (ModuleCat.{z} X) inferInstance inferInstance
    (RingedSite.Hom.moduleCat_hasDerivedCategory X) q).map f

/-- The underlying additive sheaf of the degree-`q` cohomology module sheaf of `K`. -/
@[stacks 0BKV "underlying additive cohomology sheaf"]
abbrev underlyingCohomologySheaf
    [UnivLE.{max u v, z}]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    Sheaf X.siteTopology AddCommGrpCat.{z} :=
  (underlyingSheafFunctor X).obj (cohomologySheaf X K q)

/-- The degree-`q` cohomology group of a derived module `K` over an object `U` of `X`. -/
@[stacks 0BKV "cohomology over an object of a ringed site"]
abbrev cohomologyOverObject [UnivLE.{max u v, z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (U : X.carrier) (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) : AddCommGrpCat.{z} :=
  (cohomologyPresheaf X K q).obj (op U)

/-- Sheafification of the cohomology presheaf in the category of modules recovers
cohomology in the category of module sheaves. -/
@[stacks 0BKV "module-valued sheafification of cohomology"]
theorem sheafification_moduleCohomologyPresheaf_isomorphic_cohomologySheaf
    [UnivLE.{max u v, z}]
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((PresheafOfModules.sheafification (𝟙 X.structureSheaf.obj)).obj
        (moduleCohomologyPresheaf X K q))
      (cohomologySheaf X K q) := by
  -- Match the standard target model used by `moduleCohomologyPresheafFunctor`.
  letI := HasDerivedCategory.standard (PresheafOfModules.{z} X.structureSheaf.obj)
  let F := SheafOfModules.forget.{z} X.structureSheaf
  let S := PresheafOfModules.sheafification.{z} (𝟙 X.structureSheaf.obj)
  letI : S.Additive := Functor.additive_of_preserves_binary_products S
  let P : CochainComplex (ModuleCat.{z} X) ℤ := K.as.obj
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement
    (ModuleCat.{z} X)).obj P
  -- This is the actual reflective-adjunction counit, after identity restriction of scalars.
  let e : F ⋙ S ≅ 𝟭 (ModuleCat.{z} X) :=
    Functor.isoWhiskerRight
      ((Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F
        (PresheafOfModules.Restriction.idIso X.structureSheaf.obj)) S ≪≫
      asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 X.structureSheaf.obj)).counit
  change IsIsomorphic
    (S.obj ((DerivedCategory.homologyFunctor _ q).obj
      ((Functor.KInjectiveModel.derived F).obj (DerivedCategory.Q.obj P))))
    ((DerivedCategory.homologyFunctor (ModuleCat.{z} X) q).obj
      (DerivedCategory.Q.obj P))
  exact ⟨S.mapIso ((DerivedCategory.homologyFunctor _ q).mapIso
      ((Functor.KInjectiveModel.fac F).app P)) ≪≫
    S.mapIso ((DerivedCategory.homologyFunctorFactors _ q).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≪≫
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).mapHomologyIso S q).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q).mapIso
      (((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ S))
        (ComplexShape.up ℤ)).app I) ≪≫
        (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app I ≪≫
        (Functor.mapHomologicalComplexIdIso (ModuleCat.{z} X)
          (ComplexShape.up ℤ)).app I) ≪≫
    ((DerivedCategory.homologyFunctorFactors _ q).app I).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (Functor.KInjectiveModel.inputAugmentationIso P).symm⟩

/-- Sheafifying `U ↦ H^q(U, K)` gives the underlying additive sheaf of the cohomology
module sheaf of `K`. -/
@[stacks 0BKV]
theorem sheafification_cohomologyPresheaf_isomorphic_underlyingCohomologySheaf
    [UnivLE.{max u v, z}]
    [HasSheafify X.siteTopology AddCommGrpCat.{z}]
    [IsGrothendieckAbelian (ModuleCat.{z} X)]
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    IsIsomorphic
      ((presheafToSheaf X.siteTopology AddCommGrpCat.{z}).obj
        (cohomologyPresheaf X K q))
      (underlyingCohomologySheaf X K q) := by
  obtain ⟨e⟩ := moduleCohomologyPresheaf_forget_isomorphic X K q
  obtain ⟨h⟩ := sheafification_moduleCohomologyPresheaf_isomorphic_cohomologySheaf X K q
  exact ⟨(presheafToSheaf X.siteTopology AddCommGrpCat.{z}).mapIso e.symm ≪≫
    ((PresheafOfModules.sheafificationCompToSheaf
      (𝟙 X.structureSheaf.obj)).app (moduleCohomologyPresheaf X K q)).symm ≪≫
    (underlyingSheafFunctor X).mapIso h⟩


section NonnegativeComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Functor.Derived.CohomologyComparison

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

/-- Naturality of the actual cocycle-class comparison. -/
private theorem shortCocycleComparison_naturality {S T : ShortComplex A} (φ : S ⟶ T) :
    ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫ homologyComparison F T =
      homologyComparison F S ≫ F.map (ShortComplex.homologyMap φ) := by
  let ψ : S.map F ⟶ T.map F :=
    { τ₁ := F.map φ.τ₁
      τ₂ := F.map φ.τ₂
      τ₃ := F.map φ.τ₃
      comm₁₂ := by dsimp; rw [← F.map_comp, φ.comm₁₂, F.map_comp]
      comm₂₃ := by dsimp; rw [← F.map_comp, φ.comm₂₃, F.map_comp] }
  change ShortComplex.homologyMap ψ ≫ homologyComparison F T =
    homologyComparison F S ≫ F.map (ShortComplex.homologyMap φ)
  have hc : ShortComplex.cyclesMap ψ ≫ cyclesComparison F T =
      cyclesComparison F S ≫ F.map (ShortComplex.cyclesMap φ) := by
    apply (cancel_mono (F.map T.iCycles)).mp
    rw [Category.assoc, cyclesComparison_i, ShortComplex.cyclesMap_i,
      Category.assoc, ← F.map_comp, ShortComplex.cyclesMap_i, F.map_comp,
      ← Category.assoc, cyclesComparison_i]
  apply (cancel_epi (S.map F).homologyπ).mp
  rw [← Category.assoc, ShortComplex.homologyπ_naturality, Category.assoc]
  change ShortComplex.cyclesMap ψ ≫
      (T.map F).homologyπ ≫ homologyComparison F T =
    (S.map F).homologyπ ≫ homologyComparison F S ≫ F.map (ShortComplex.homologyMap φ)
  rw [homologyπ_homologyComparison, homologyπ_homologyComparison_assoc,
    ← Category.assoc, hc, Category.assoc, ← F.map_comp,
    ← ShortComplex.homologyπ_naturality, F.map_comp]

private theorem cocycleComparison_naturality {K L : CochainComplex A ℤ}
    (f : K ⟶ L) (q : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) q ≫
        homologyComparison F (L.sc q) =
      homologyComparison F (K.sc q) ≫ F.map (HomologicalComplex.homologyMap f q) := by
  exact shortCocycleComparison_naturality F
    ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) q).map f)

/-- At the initial degree there are no boundaries, so left exactness suffices. -/
private theorem cocycleComparison_isIso_of_strictlyGE
    (K : CochainComplex A ℤ) [K.IsStrictlyGE 0] :
    IsIso (homologyComparison F (K.sc 0)) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hK : K.d (-1) 0 = 0 := (K.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src _ _
  have hL : L.d (-1) 0 = 0 := by
    change F.map (K.d (-1) 0) = 0
    rw [hK, F.map_zero]
  haveI : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) hK
  haveI : IsIso (L.homologyπ 0) := L.isIso_homologyπ (-1) 0 (by simp) hL
  haveI : IsIso (cyclesComparison F (K.sc 0)) := by
    rw [← cyclesComparisonIso_hom]
    infer_instance
  haveI : IsIso (K.sc 0).homologyπ := by
    change IsIso (K.homologyπ 0)
    infer_instance
  haveI : IsIso ((K.sc 0).map F).homologyπ := by
    change IsIso (L.homologyπ 0)
    infer_instance
  haveI : IsIso (((K.sc 0).map F).homologyπ ≫ homologyComparison F (K.sc 0)) := by
    rw [homologyπ_homologyComparison]
    infer_instance
  exact IsIso.of_isIso_comp_left ((K.sc 0).map F).homologyπ _

/-- A nonnegative complex can be compared with a nonnegative complex of
injectives. The existential is used only in proofs, never to define comparison data.
The first arrow is the lower-truncation projection `K ⟶ τ≥0 K`. -/
private theorem exists_nonnegative_injective_comparison [EnoughInjectives A]
    (K : CochainComplex A ℤ) [K.IsGE 0] :
    ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsStrictlyGE 0 ∧ I.IsKInjective ∧ QuasiIso f := by
  obtain ⟨I, i, hi, hI, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.truncGE 0) 0
  letI := hi
  letI := hI
  letI := hge
  exact ⟨I, K.πTruncGE 0 ≫ i, hge,
    CochainComplex.isKInjective_of_injective I 0, inferInstance⟩

omit [PreservesFiniteLimits F] in
/-- Left t-exactness on a K-injective representative, proved using an actual bounded
below injective comparison. -/
private theorem map_kInjective_isGE [EnoughInjectives A]
    (K : CochainComplex A ℤ) [K.IsGE 0] [K.IsKInjective] :
    CochainComplex.IsGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) 0 := by
  obtain ⟨I, f, hge, hI, hf⟩ := exists_nonnegative_injective_comparison K
  letI := hge
  letI := hI
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  haveI : QuasiIso ((F.mapHomologicalComplex _).map f) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  rw [CochainComplex.isGE_iff]
  intro q hq
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (CochainComplex.isZero_of_isGE ((F.mapHomologicalComplex _).obj I) 0 q hq).of_iso
    (asIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map f) q))

/-- The cocycle-class comparison is invertible for a nonnegative K-injective
representative. Both homology maps used to transport the result come from a homotopy
equivalence, rather than from an admitted cohomology comparison. -/
private theorem cocycleComparison_isIso_of_isGE [EnoughInjectives A]
    (K : CochainComplex A ℤ) [K.IsGE 0] [K.IsKInjective] :
    IsIso (homologyComparison F (K.sc 0)) := by
  obtain ⟨I, f, hge, hI, hf⟩ := exists_nonnegative_injective_comparison K
  letI := hge
  letI := hI
  letI := hf
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  haveI : QuasiIso ((F.mapHomologicalComplex _).map f) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨F.mapHomotopyEquiv e, congrArg (F.mapHomologicalComplex _).map he⟩
  haveI := cocycleComparison_isIso_of_strictlyGE F I
  haveI : IsIso (homologyComparison F (K.sc 0) ≫
      F.map (HomologicalComplex.homologyMap f 0)) := by
    rw [← cocycleComparison_naturality F f 0]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.map (HomologicalComplex.homologyMap f 0))

end NonnegativeComplex


section Nonnegative

set_option backward.isDefEq.respectTransparency false

variable [UnivLE.{max u v, z}] [IsGrothendieckAbelian (ModuleCat.{z} X)]

/-- The specified K-injective replacement used to compute the canonical presheaf.
It is independent of any vanishing assumption. -/
abbrev cohomologyPresheafModel (K : RingedSite.Hom.ModuleDerived.{z} X) :
    CochainComplex (ModuleCat.{z} X) ℤ :=
  (CochainComplex.KInjectiveResolution.Construction.replacement
    (ModuleCat.{z} X)).obj K.as.obj

/-- Computation on the specified replacement, using the universal comparison of
right-derived models. No representative is selected from an existence theorem. -/
def cohomologyPresheafModelIso (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    cohomologyPresheaf X K q ≅
      (((underlyingPresheafFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cohomologyPresheafModel X K)).homology q := by
  let F := underlyingPresheafFunctor X
  have hDerived : (underlyingPresheafDerived X).IsRightDerivedFunctor
      (Functor.RightDerived.Cochain.unit F)
      (HomologicalComplex.quasiIso (ModuleCat.{z} X) (ComplexShape.up ℤ)) :=
    Functor.RightDerived.Cochain.isRightDerived F
  let e := @Functor.KInjectiveModel.isoOfModel _ _ _ _ _ _ _ _ _
    F _ (underlyingPresheafDerived X) (Functor.RightDerived.Cochain.unit F) hDerived
  exact (DerivedCategory.homologyFunctor _ q).mapIso (e.app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      ((Functor.KInjectiveModel.fac F).app K.as.obj) ≪≫
    (DerivedCategory.homologyFunctorFactors _ q).app _

/-- The replacement augmentation, reversed after localization, identifies its
cohomology with the original cohomology sheaf. -/
def cohomologyPresheafModelHomologyIso
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    (cohomologyPresheafModel X K).homology q ≅ cohomologySheaf X K q :=
  ((DerivedCategory.homologyFunctorFactors _ q).app _).symm ≪≫
    (DerivedCategory.homologyFunctor _ q).mapIso
      (Functor.KInjectiveModel.inputAugmentationIso K.as.obj).symm

/-- The specified cocycle-class comparison to the underlying cohomology sheaf.
Its direction is `H^q(R inclusion K) ⟶ inclusion(H^q K)`. The map exists in all
degrees, and is proved invertible in degree zero under negative vanishing. -/
def cohomologyPresheafComparison (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    cohomologyPresheaf X K q ⟶ (underlyingCohomologySheaf X K q).obj :=
  (cohomologyPresheafModelIso X K q).hom ≫
    Functor.Derived.CohomologyComparison.homologyComparison
      (underlyingPresheafFunctor X) ((cohomologyPresheafModel X K).sc q) ≫
    (underlyingPresheafFunctor X).map (cohomologyPresheafModelHomologyIso X K q).hom

/-- On the specified model, the comparison is exactly the cocycle-class map,
followed by the inverse of the replacement augmentation on cohomology. -/
@[reassoc]
theorem cohomologyPresheafComparison_model
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ) :
    (cohomologyPresheafModelIso X K q).inv ≫ cohomologyPresheafComparison X K q =
      Functor.Derived.CohomologyComparison.homologyComparison
        (underlyingPresheafFunctor X) ((cohomologyPresheafModel X K).sc q) ≫
        (underlyingPresheafFunctor X).map (cohomologyPresheafModelHomologyIso X K q).hom := by
  simp [cohomologyPresheafComparison]

/-- Restriction naturality of the specified comparison. -/
@[reassoc]
theorem cohomologyPresheafComparison_naturality
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ)
    {U V : X.carrierᵒᵖ} (f : U ⟶ V) :
    (cohomologyPresheaf X K q).map f ≫ (cohomologyPresheafComparison X K q).app V =
      (cohomologyPresheafComparison X K q).app U ≫
        (underlyingCohomologySheaf X K q).obj.map f :=
  (cohomologyPresheafComparison X K q).naturality f

/-- Negative cohomology sheaf vanishing gives the required lower bound on the
specified replacement. -/
theorem cohomologyPresheafModel_isGE (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    (cohomologyPresheafModel X K).IsGE 0 := by
  rw [CochainComplex.isGE_iff]
  intro q hq
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hK q hq).of_iso (cohomologyPresheafModelHomologyIso X K q)

/-- The lower truncation used in the nonnegative calculation points out of the
representative, and is a quasi-isomorphism under precisely negative vanishing. -/
theorem cohomologyPresheafModel_truncGE_zero_quasiIso
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    QuasiIso ((cohomologyPresheafModel X K).πTruncGE 0) := by
  haveI := cohomologyPresheafModel_isGE X K hK
  infer_instance

/-- The specified degree-zero comparison is invertible. The proof uses
`K ⟶ τ≥0 K` on a representative, a nonnegative injective resolution, and the
left t-exactness calculation above; no comparison is admitted. -/
theorem cohomologyPresheafComparison_zero_isIso
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    IsIso (cohomologyPresheafComparison X K 0) := by
  haveI := cohomologyPresheafModel_isGE X K hK
  haveI : (cohomologyPresheafModel X K).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ _
  haveI := cocycleComparison_isIso_of_isGE
    (underlyingPresheafFunctor X) (cohomologyPresheafModel X K)
  unfold cohomologyPresheafComparison
  infer_instance

/-- The zero-degree comparison and its unique inverse. The inverse points from
sections of the cohomology sheaf to hypercohomology. -/
def cohomologyPresheafZeroIso (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    cohomologyPresheaf X K 0 ≅ (underlyingCohomologySheaf X K 0).obj := by
  letI := cohomologyPresheafComparison_zero_isIso X K hK
  exact asIso (cohomologyPresheafComparison X K 0)

@[simp]
theorem cohomologyPresheafZeroIso_hom (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    (cohomologyPresheafZeroIso X K hK).hom = cohomologyPresheafComparison X K 0 := rfl

/-- The two directions are inverse on every object of the site. -/
@[simp, reassoc]
theorem cohomologyPresheafZeroIso_hom_inv_app
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) (U : X.carrierᵒᵖ) :
    (cohomologyPresheafComparison X K 0).app U ≫
      (cohomologyPresheafZeroIso X K hK).inv.app U = 𝟙 _ :=
  (cohomologyPresheafZeroIso X K hK).hom_inv_id_app U

@[simp, reassoc]
theorem cohomologyPresheafZeroIso_inv_hom_app
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) (U : X.carrierᵒᵖ) :
    (cohomologyPresheafZeroIso X K hK).inv.app U ≫
      (cohomologyPresheafComparison X K 0).app U = 𝟙 _ :=
  (cohomologyPresheafZeroIso X K hK).inv_hom_id_app U

/-- Objectwise bijectivity refers to the specified cocycle-class map. -/
theorem cohomologyPresheafComparison_zero_bijective
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) (U : X.carrierᵒᵖ) :
    Function.Bijective ((cohomologyPresheafComparison X K 0).app U) := by
  letI := cohomologyPresheafComparison_zero_isIso X K hK
  exact (ConcreteCategory.bijective_of_isIso ((cohomologyPresheafComparison X K 0).app U))

/-- Restriction naturality of the inverse comparison. -/
@[reassoc]
theorem cohomologyPresheafZeroIso_inv_naturality
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i))
    {U V : X.carrierᵒᵖ} (f : U ⟶ V) :
    (underlyingCohomologySheaf X K 0).obj.map f ≫
        (cohomologyPresheafZeroIso X K hK).inv.app V =
      (cohomologyPresheafZeroIso X K hK).inv.app U ≫ (cohomologyPresheaf X K 0).map f :=
  (cohomologyPresheafZeroIso X K hK).inv.naturality f

/-- For a nonnegative derived object, degree-zero hypercohomology is already a
sheaf, without imposing any sheafification or geometric hypotheses. -/
theorem cohomologyPresheaf_zero_isSheaf
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    Presheaf.IsSheaf X.siteTopology (cohomologyPresheaf X K 0) := by
  exact (Presheaf.isSheaf_of_iso_iff (cohomologyPresheafZeroIso X K hK)).mpr
    (underlyingCohomologySheaf X K 0).property

/-- All negative-degree values vanish on every object of the site. -/
theorem cohomologyPresheaf_isZero_of_neg
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) (q : ℤ) (hq : q < 0) :
    IsZero (cohomologyPresheaf X K q) := by
  haveI := cohomologyPresheafModel_isGE X K hK
  haveI : (cohomologyPresheafModel X K).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ _
  haveI := map_kInjective_isGE (underlyingPresheafFunctor X) (cohomologyPresheafModel X K)
  exact (CochainComplex.isZero_of_isGE (((underlyingPresheafFunctor X).mapHomologicalComplex _).obj
    (cohomologyPresheafModel X K)) 0 q hq).of_iso
      (cohomologyPresheafModelIso X K q)

theorem cohomologyOverObject_isZero_of_neg
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i))
    (U : X.carrier) (q : ℤ) (hq : q < 0) :
    IsZero (cohomologyOverObject X U K q) :=
  Functor.map_isZero ((evaluation _ _).obj (op U))
    (cohomologyPresheaf_isZero_of_neg X K hK q hq)

/-- Left t-exactness of the actual total right-derived underlying-presheaf
functor at the nonnegative bound. -/
theorem underlyingPresheafDerived_isGE_zero
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (cohomologySheaf X K i)) :
    ((underlyingPresheafDerived X).obj K).IsGE 0 := by
  rw [DerivedCategory.isGE_iff]
  exact cohomologyPresheaf_isZero_of_neg X K hK

omit [IsGrothendieckAbelian (ModuleCat.{z} X)] in
/-- Forgetting the module action reflects zero cohomology sheaves. This lets
source-facing applications state negative vanishing on the underlying sheaves. -/
theorem cohomologySheaf_isZero_of_underlying
    (K : RingedSite.Hom.ModuleDerived.{z} X) (q : ℤ)
    (h : IsZero (underlyingCohomologySheaf X K q)) : IsZero (cohomologySheaf X K q) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (underlyingSheafFunctor X).map_injective
  simpa using (IsZero.iff_id_eq_zero _).mp h

/-- Underlying-sheaf formulation of the same specified zero comparison. -/
theorem cohomologyPresheafComparison_zero_isIso_of_underlying
    (K : RingedSite.Hom.ModuleDerived.{z} X)
    (hK : ∀ i : ℤ, i < 0 → IsZero (underlyingCohomologySheaf X K i)) :
    IsIso (cohomologyPresheafComparison X K 0) :=
  cohomologyPresheafComparison_zero_isIso X K
    (fun i hi => cohomologySheaf_isZero_of_underlying X K i (hK i hi))

end Nonnegative

end RingedSite.Hom.ModuleDerived

namespace RingedSiteCohomology

/- The notation keeps the source-facing formulas short while all owners remain in
`RingedSite.Hom.ModuleDerived`. -/
@[inherit_doc RingedSite.Hom.ModuleDerived.cohomologyPresheaf]
scoped[RingedSiteCohomology] notation3:max "𝓗'[" q:max "](" X ", " K ")" =>
  RingedSite.Hom.ModuleDerived.cohomologyPresheaf X K q

@[inherit_doc RingedSite.Hom.ModuleDerived.cohomologySheaf]
scoped[RingedSiteCohomology] notation3:max "𝓗[" q:max "](" X ", " K ")" =>
  RingedSite.Hom.ModuleDerived.cohomologySheaf X K q

@[inherit_doc RingedSite.Hom.ModuleDerived.cohomologyOverObject]
scoped[RingedSiteCohomology] notation3:max "H^" q:max "(" U ", " K ")" =>
  RingedSite.Hom.ModuleDerived.cohomologyOverObject _ U K q

end RingedSiteCohomology
