module

public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization.Homology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of the derived internal Hom on a ringed site

The internal Hom is the existing sheaf-Hom complex with a K-injective target model,
not the right adjoint for an arbitrary tensor product. We use its commutative ring-sheaf
presentation and max-universe interface. No additional closed-monoidal structure is chosen.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSite.Hom
open scoped RingedSiteDerived RingedSiteCohomology RingedSiteDerivedSections

noncomputable section

universe u v

namespace RingedSite.Hom.ModuleDerived.InternalHom.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable (O : Sheaf J CommRingCat.{max u v})

local notation "X" => RingedSite.ofCommRingSheaf J O

/-- The slice model in the section comparison is the existing localized restriction. -/
theorem overComplex_eq_localizedRestriction (U : C)
    (F : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    InternalHom.overComplex U F = (localizedRestrictionComplex X U).obj F := rfl

/-- Ambient K-injectivity suffices for the local target in the section comparison. -/
theorem overComplex_isKInjective
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] : _root_.CochainComplex.IsKInjective (InternalHom.overComplex U I) :=
  localizedRestrictionComplex_isKInjective X U I

/-- The specified K-flat replacement and K-injective target give a K-injective
representative for the sheaf-valued RHom. This is the existing strict Hom construction. -/
theorem kFlatModel_isKInjective
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (P I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (hP : P.IsKFlat) [I.IsKInjective] :
    (InternalHom.modelComplex P I).IsKInjective :=
  SheafOfModules.RingedSite.IHom.isKInjective_of_isKFlat hP

/-- The section comparison for specified models, with all replacement hypotheses retained.
The map is constructed from `a` by Hom functoriality; K-flatness additionally ensures that
its replacement sheaf Hom model computes derived sections without another resolution. -/
theorem kFlatReplacement_comparison_quasiIso
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    {P F : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) [QuasiIso a] (hP : P.IsKFlat)
    (I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] :
    (InternalHom.modelComplex P I).IsKInjective ∧
      QuasiIso (InternalHom.replacementComparison U a I) := by
  letI := overComplex_isKInjective O U I
  exact ⟨kFlatModel_isKInjective O P I hP,
    InternalHom.replacementComparison_quasiIso U a I⟩

/-- The actual section comparison, followed by the canonical K-injective Hom-cohomology
map. This gives a specified additive map for specified models, without choosing an isomorphism. -/
def sectionsH0ToLocalizedHom
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] :
    (InternalHom.sectionsComplex U F I).homology (0 : ℤ) →+
      ((localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj F) ⟶
        (localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj I)) :=
  (LocalizedRestriction.Homology.zeroAddEquiv X U F I).toAddMonoidHom.comp
    (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) 0).hom

/-- The section map computes localized derived Hom in degree zero. -/
theorem sectionsH0ToLocalizedHom_bijective
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] : Function.Bijective (sectionsH0ToLocalizedHom O U F I) := by
  letI := InternalHom.sectionsComparison_isIso U F I
  exact (LocalizedRestriction.Homology.zeroAddEquiv X U F I).bijective.comp
    (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) 0))

/-- Forward computation uses the homology of the actual section comparison. -/
@[simp]
theorem sectionsH0ToLocalizedHom_apply
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] (x : (InternalHom.sectionsComplex U F I).homology (0 : ℤ)) :
    sectionsH0ToLocalizedHom O U F I x =
      LocalizedRestriction.Homology.zeroAddEquiv X U F I
        (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) 0 x) := rfl

/-- In every integer degree, the actual sheaf-Hom section comparison followed by
localized K-injective Hom cohomology. This is ordinary section cohomology;
identifying it with hypercohomology additionally requires a K-flat source. -/
def sectionsDegreeToLocalizedHom
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] (n : ℤ) :
    (InternalHom.sectionsComplex U F I).homology n →+
      ((localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj F) ⟶
        ((localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj I))⟦n⟧) :=
  (LocalizedRestriction.Homology.degreeAddEquiv X U F I n).toAddMonoidHom.comp
    (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) n).hom

/-- Invertibility follows from the explicit product-section inverse, in all degrees. -/
theorem sectionsDegreeToLocalizedHom_bijective
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] (n : ℤ) :
    Function.Bijective (sectionsDegreeToLocalizedHom O U F I n) := by
  letI := InternalHom.sectionsComparison_isIso U F I
  exact (LocalizedRestriction.Homology.degreeAddEquiv X U F I n).bijective.comp
    (ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) n))

/-- The unique inverse of the specified section-to-local-Hom map. -/
def sectionsDegreeAddEquiv
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] (n : ℤ) :
    (InternalHom.sectionsComplex U F I).homology n ≃+
      ((localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj F) ⟶
        ((localizedRestrictionDerived X U).obj (DerivedCategory.Q.obj I))⟦n⟧) :=
  AddEquiv.ofBijective (sectionsDegreeToLocalizedHom O U F I n)
    (sectionsDegreeToLocalizedHom_bijective O U F I n)

@[simp]
theorem sectionsDegreeAddEquiv_apply
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : C)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    [I.IsKInjective] (n : ℤ) (x : (InternalHom.sectionsComplex U F I).homology n) :
    sectionsDegreeAddEquiv O U F I n x =
      LocalizedRestriction.Homology.degreeAddEquiv X U F I n
        (HomologicalComplex.homologyMap (InternalHom.sectionsComparison U F I) n x) := rfl

/-- Actual derived underlying sections of RHom computed on the specified K-injective
cell-source model. The comparison is the native uniqueness map for right-derived functors. -/
def replacementModelPresheafIso
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    (L M : ModuleDerived.{max u v} X) :
    (underlyingPresheafDerived X).obj (InternalHom.obj L M) ≅
      DerivedCategory.Q.obj
        (((underlyingPresheafFunctor X).mapHomologicalComplex (.up ℤ)).obj
          (InternalHom.replacementModel L M)) := by
  let F := underlyingPresheafFunctor X
  let P := InternalHom.replacementModel L M
  letI : P.IsKInjective := InternalHom.replacementModel_isKInjective L M
  letI := Functor.RightDerived.Homotopy.kInjectiveModelUnit_isIso F P
  have hDerived : (underlyingPresheafDerived X).IsRightDerivedFunctor
      (Functor.RightDerived.Cochain.unit F)
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} X) (.up ℤ)) :=
    Functor.RightDerived.Cochain.isRightDerived F
  let e := @Functor.KInjectiveModel.isoOfModel _ _ _ _ _ _ _ _ _
    F _ (underlyingPresheafDerived X) (Functor.RightDerived.Cochain.unit F) hDerived
  exact (underlyingPresheafDerived X).mapIso (InternalHom.replacementModelIso L M) ≪≫
    (e.app (DerivedCategory.Q.obj P)).symm ≪≫
    (asIso ((Functor.KInjectiveModel.unit F).app P)).symm

/-- Restriction of actual sheaf-Hom sections along a site morphism. In each
 degree this is the underlying presheaf restriction of the product sheaf itself. -/
def sectionsRestriction
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    {U V : C} (f : V ⟶ U)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    InternalHom.sectionsComplex U F I ⟶ InternalHom.sectionsComplex V F I where
  f n := ((underlyingPresheafFunctor X).obj ((InternalHom.modelComplex F I).X n)).map f.op
  comm' n m _ :=
    ((underlyingPresheafFunctor X).map ((InternalHom.modelComplex F I).d n m)).naturality f.op

/-- The restriction map is the actual presheaf map, before any Hom-complex comparison. -/
@[simp]
theorem sectionsRestriction_f
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U V : C) (f : V ⟶ U)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    (sectionsRestriction O f F I).f n =
      ((underlyingPresheafFunctor X).obj ((InternalHom.modelComplex F I).X n)).map f.op := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Projection of an actually restricted product section is restriction of its
local homogeneous morphism. This is the section-complex restriction square on slices. -/
theorem sectionsRestriction_sectionsComparison_f_v
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    {U V : C} (f : V ⟶ U)
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) (z : (InternalHom.sectionsComplex U F I).X n)
    (p q : ℤ) (hpq : p + n = q) :
    ((InternalHom.sectionsComparison V F I).f n
      ((sectionsRestriction O f F I).f n z)).v p q hpq =
      SheafOfModules.RingedSite.InternalHom.restrictFun O (F.X p) (I.X q) f.op
        (((InternalHom.sectionsComparison U F I).f n z).v p q hpq) := by
  subst q
  simp only [InternalHom.sectionsComparison_f_v, eqToHom_refl, Category.comp_id]
  exact ConcreteCategory.congr_hom
    (((underlyingPresheafFunctor X).map
      (Pi.π (CochainComplex.InternalHom.family F I n) p)).naturality f.op) z

set_option backward.isDefEq.respectTransparency false in
/-- Homology commutes with evaluation naturally in the object of the site. -/
theorem evaluation_mapHomologyIso_inv_naturality
    (K : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ℤ)
    {U V : C} (f : V ⟶ U) (n : ℤ) :
    (K.homology n).map f.op ≫
        (K.mapHomologyIso ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj
          (Opposite.op V)) n).inv =
      (K.mapHomologyIso ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj
          (Opposite.op U)) n).inv ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex
            ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map f.op) (.up ℤ)).app K) n := by
  change _ = _ ≫ CategoryTheory.ShortComplex.homologyMap
    ((K.sc n).mapNatTrans ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map f.op))
  rw [CategoryTheory.ShortComplex.homologyMap_mapNatTrans]
  simp only [HomologicalComplex.mapHomologyIso, Iso.inv_hom_id_assoc]
  rfl

/-- All-degree hypercohomology of the actual RHom is identified with ordinary sections
of its specified K-injective sheaf-Hom model, before making any Hom-complex comparison. -/
def replacementModelCohomologyIso
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    (U : C) (L M : ModuleDerived.{max u v} X) (n : ℤ) :
    cohomologyOverObject X U (InternalHom.obj L M) n ≅
      (InternalHom.sectionsComplex U (InternalHom.flatSourceModel L)
        (InternalHom.injectiveModel M)).homology n := by
  let F := underlyingPresheafFunctor X
  let E := (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (Opposite.op U)
  let P := InternalHom.replacementModel L M
  exact E.mapIso ((DerivedCategory.homologyFunctor _ n).mapIso
      (replacementModelPresheafIso O L M)) ≪≫
    E.mapIso ((DerivedCategory.homologyFunctorFactors _ n).app
      ((F.mapHomologicalComplex (.up ℤ)).obj P)) ≪≫
    (((F.mapHomologicalComplex (.up ℤ)).obj P).mapHomologyIso E n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) n).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ E)) (.up ℤ)).app P)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replacement-model comparison intertwines the true cohomology presheaf
restriction with restriction of the actual sheaf-Hom section complex, in every degree. -/
theorem replacementModelCohomologyIso_naturality
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    {U V : C} (f : V ⟶ U) (L M : ModuleDerived.{max u v} X) (n : ℤ) :
    (cohomologyPresheaf X (InternalHom.obj L M) n).map f.op ≫
        (replacementModelCohomologyIso O V L M n).hom =
      (replacementModelCohomologyIso O U L M n).hom ≫
        HomologicalComplex.homologyMap
          (sectionsRestriction O f (InternalHom.flatSourceModel L)
            (InternalHom.injectiveModel M)) n := by
  let F := underlyingPresheafFunctor X
  let P := InternalHom.replacementModel L M
  let K := (F.mapHomologicalComplex (.up ℤ)).obj P
  let a := (DerivedCategory.homologyFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) n).map
    (replacementModelPresheafIso O L M).hom
  let b := ((DerivedCategory.homologyFunctorFactors
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) n).app K).hom
  have hc (T : C) :
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (underlyingPresheafFunctor X ⋙
          (evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (Opposite.op T)))
        (.up ℤ)).app (InternalHom.replacementModel L M)).hom = 𝟙 _ := by
    ext i
    rfl
  simp only [replacementModelCohomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  erw [hc V, hc U]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  erw [CategoryTheory.Category.comp_id, CategoryTheory.Category.comp_id]
  simp only [CategoryTheory.Category.assoc]
  change _ ≫ a.app (Opposite.op V) ≫ b.app (Opposite.op V) ≫ _ =
    a.app (Opposite.op U) ≫ b.app (Opposite.op U) ≫ _ ≫ _
  erw [a.naturality_assoc f.op, b.naturality_assoc f.op]
  have hr :
      ((NatTrans.mapHomologicalComplex
        ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).map f.op) (.up ℤ)).app K) =
        sectionsRestriction O f (InternalHom.flatSourceModel L)
          (InternalHom.injectiveModel M) := by
    ext i
    rfl
  have ht := evaluation_mapHomologyIso_inv_naturality K f n
  erw [hr] at ht
  convert congrArg
    (fun t ↦ a.app (Opposite.op U) ≫ b.app (Opposite.op U) ≫ t) ht using 1 <;> rfl

/-- The all-degree comparison for actual RHom hypercohomology. Both endpoint transports
come from the fixed cell augmentation and the fixed target augmentation. -/
def degreeIso
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    (U : C) (L M : ModuleDerived.{max u v} X) (n : ℤ) :
    AddCommGrpCat.uliftFunctor.{(max u v) + 1, max u v}.obj
        (cohomologyOverObject X U (InternalHom.obj L M) n) ≅
      AddCommGrpCat.of ((localizedRestrictionDerived X U).obj L ⟶
        ((localizedRestrictionDerived X U).obj M)⟦n⟧) := by
  let e := (sectionsDegreeAddEquiv O U (InternalHom.flatSourceModel L)
    (InternalHom.injectiveModel M) n).trans
      (Iso.homCongrAddEquiv
        ((localizedRestrictionDerived X U).mapIso (InternalHom.flatSourceModelIso L))
        (asIso (((localizedRestrictionDerived X U).mapIso
          (InternalHom.injectiveModelIso M)).hom⟦n⟧')))
  exact AddCommGrpCat.uliftFunctor.mapIso (replacementModelCohomologyIso O U L M n) ≪≫
    (AddEquiv.ulift.trans e).toAddCommGrpIso

/-- Lemma 21.35.1 (08JA), objectwise form: degree-zero cohomology of the derived internal Hom
computes morphisms after restriction to `X/U`. The object is the actual K-injective
sheaf RHom over the commutative ring sheaf `O` (equation-internal-hom). -/
@[stacks 08JA "objectwise derived internal-Hom cohomology"]
theorem objectwiseH0_isomorphic_localizedHom
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [HasBinaryProducts C]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    (U : X)
    [(localizedRestriction X U).Additive]
    [PreservesFiniteLimits (localizedRestriction X U)]
    [PreservesFiniteColimits (localizedRestriction X U)]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    (L M : ModuleDerived.{max u v} X) :
    IsIsomorphic
      (AddCommGrpCat.uliftFunctor.{(max u v) + 1, max u v}.obj
        (cohomologyOverObject.{max u v} X U
          (InternalHom.obj (J := J) (O := O) L M) (0 : ℤ)))
      (AddCommGrpCat.of (((j[U]⁻¹).obj L) ⟶ ((j[U]⁻¹).obj M))) := by
  letI : HasSheafify J AddCommGrpCat.{max u v} :=
    SheafOfModules.PullbackExactness.hasSheafify_of_weak J
  let P := InternalHom.flatSourceModel L
  let I := InternalHom.injectiveModel M
  let e := (AddEquiv.ofBijective (sectionsH0ToLocalizedHom O U P I)
    (sectionsH0ToLocalizedHom_bijective O U P I)).trans
      (Iso.homCongrAddEquiv
        ((localizedRestrictionDerived X U).mapIso (InternalHom.flatSourceModelIso L))
        ((localizedRestrictionDerived X U).mapIso (InternalHom.injectiveModelIso M)))
  exact ⟨AddCommGrpCat.uliftFunctor.mapIso (replacementModelCohomologyIso O U L M 0) ≪≫
    (AddEquiv.ulift.trans e).toAddCommGrpIso⟩

section GlobalModel

set_option backward.isDefEq.respectTransparency false

/-- Ordinary global sections of the specified sheaf-Hom models. -/
def globalSectionsComplex
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    CochainComplex AddCommGrpCat.{max u v} ℤ :=
  ((moduleGlobalSectionsAdditiveFunctor X).mapHomologicalComplex (.up ℤ)).obj
    (InternalHom.modelComplex F I)

/-- Compatible local sections are the underlying elements of the canonical module-valued
global-sections object. -/
noncomputable def moduleSectionsEquiv
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (M : SheafOfModules.{max u v} (SheafOfModules.RingedSite.ringSheaf J O)) :
    (moduleGlobalSectionsFunctor.{max u v} X).obj M ≃ M.sections :=
  Types.isLimitEquivSections
    (isLimitOfPreserves
      (forget (_root_.ModuleCat.{max u v} (globalSectionsRing X)))
      (limit.isLimit (moduleGlobalSectionsDiagram X M)))

/-- Additive form of `moduleSectionsEquiv`, with the arbitrary right-adjoint global sections
functor transported through its canonical forgetful comparison. -/
noncomputable def globalSectionsToSections
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (M : SheafOfModules.{max u v} (SheafOfModules.RingedSite.ringSheaf J O)) :
    (moduleGlobalSectionsAdditiveFunctor X).obj M ≃ M.sections := by
  let e := (ModuleSections.globalSectionsForgetIso X).app M
  let eAdd :
      ((moduleGlobalSectionsFunctor.{max u v} X ⋙
        forget₂ (_root_.ModuleCat.{max u v} (globalSectionsRing X)) AddCommGrpCat.{max u v}).obj M) ≃+
        (moduleGlobalSectionsAdditiveFunctor X).obj M :=
    { toFun := ConcreteCategory.hom e.hom
      invFun := ConcreteCategory.hom e.inv
      left_inv := by
        intro x
        exact ConcreteCategory.congr_hom e.hom_inv_id x
      right_inv := by
        intro x
        exact ConcreteCategory.congr_hom e.inv_hom_id x
      map_add' := by
        intro x y
        exact map_add (ConcreteCategory.hom e.hom) x y }
  exact eAdd.symm.toEquiv.trans (moduleSectionsEquiv O M)

/-- The underlying (canonical) function from global internal-Hom sections to module-sheaf
morphisms. -/
noncomputable def globalSectionsHomFun
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F G : SheafOfModules.{max u v} (SheafOfModules.RingedSite.ringSheaf J O)) :
    (moduleGlobalSectionsAdditiveFunctor X).obj
        (SheafOfModules.RingedSite.InternalHom.obj O F G) → (F ⟶ G) :=
  fun s ↦ SheafOfModules.RingedSite.InternalHom.sectionsHomEquiv O F G
    (globalSectionsToSections O
      (SheafOfModules.RingedSite.InternalHom.obj O F G) s)

/- The additive verification is isolated as a named property so the canonical inverse below
   remains explicit and does not use a choice of preimage. -/
theorem globalSectionsHomFun_add
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F G : SheafOfModules.{max u v} (SheafOfModules.RingedSite.ringSheaf J O))
    (s t : (moduleGlobalSectionsAdditiveFunctor X).obj
      (SheafOfModules.RingedSite.InternalHom.obj O F G)) :
    globalSectionsHomFun O F G (s + t) =
      globalSectionsHomFun O F G s + globalSectionsHomFun O F G t := by
  ext U x
  change SheafOfModules.RingedSite.InternalHom.LocalHom.evalRight O F G U
      ((globalSectionsToSections O _ (s + t)).val U) x = _
  have h : (globalSectionsToSections O _ (s + t)).val U =
      (globalSectionsToSections O _ s).val U +
        (globalSectionsToSections O _ t).val U := by
    change ((limit.π (moduleGlobalSectionsDiagram X _) U).hom
      (((ModuleSections.globalSectionsForgetIso X).app _).inv.hom (s + t))) = _
    simp only [map_add]
    rfl
  rw [h, SheafOfModules.RingedSite.InternalHom.LocalHom.evalRight_add]
  rfl

/-- Global sections of an internal-Hom sheaf, followed by `sectionsHomEquiv`, give the
canonical module-sheaf Hom group. -/
noncomputable def globalSectionsHomAddEquiv
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F G : SheafOfModules.{max u v} (SheafOfModules.RingedSite.ringSheaf J O)) :
    (moduleGlobalSectionsAdditiveFunctor X).obj
        (SheafOfModules.RingedSite.InternalHom.obj O F G) ≃+ (F ⟶ G) where
  toEquiv :=
    (globalSectionsToSections O
      (SheafOfModules.RingedSite.InternalHom.obj O F G)).trans
      (SheafOfModules.RingedSite.InternalHom.sectionsHomEquiv O F G)
  map_add' := by
    intro s t
    simpa [globalSectionsHomFun] using globalSectionsHomFun_add O F G s t

/-- Convert a global section of a homogeneous sheaf-Hom component into its family of
degree-`n` module-sheaf morphisms. -/
def globalSectionsCochain
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    (globalSectionsComplex O F I).X n →+
      _root_.CochainComplex.HomComplex.Cochain F I n where
  toFun z := _root_.CochainComplex.HomComplex.Cochain.mk fun p q hpq ↦
    globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))
      (((moduleGlobalSectionsAdditiveFunctor X).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z) ≫
      eqToHom (congrArg I.X hpq)
  map_zero' := by
    apply _root_.CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    simp only [_root_.CochainComplex.HomComplex.Cochain.mk_v,
      _root_.CochainComplex.HomComplex.Cochain.zero_v]
    erw [((moduleGlobalSectionsAdditiveFunctor X).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom.map_zero]
    simp
  map_add' z z' := by
    apply _root_.CochainComplex.HomComplex.Cochain.ext
    intro p q hpq
    simp only [_root_.CochainComplex.HomComplex.Cochain.mk_v,
      _root_.CochainComplex.HomComplex.Cochain.add_v]
    erw [((moduleGlobalSectionsAdditiveFunctor X).map
      (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom.map_add]
    simp only [AddEquiv.map_add]
    rw [Preadditive.add_comp]

/-- Assemble a family of module-sheaf morphisms into a section of the product-valued
internal-Hom component. -/
def globalSectionsComparisonDegreeInverse
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    (_root_.CochainComplex.HomComplex F I).X n ⟶
      (globalSectionsComplex O F I).X n := by
  letI : HasLimitsOfShape (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ
      (_root_.ModuleCat.{max u v} (globalSectionsRing X)) :=
    moduleGlobalSectionsHasLimitsOfShape X
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsDiagramFunctor.{max u v} X) := by
    apply preservesLimitsOfShape_of_evaluation (moduleGlobalSectionsDiagramFunctor.{max u v} X)
      (Discrete ℤ)
    intro U
    change PreservesLimitsOfShape (Discrete ℤ)
      (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U ⋙
        _root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom)
    letI : PreservesLimitsOfShape (Discrete ℤ)
        (_root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom) :=
      ⟨fun {K} ↦ _root_.ModuleCat.preservesLimit_restrictScalars _ K⟩
    constructor
    intro K
    constructor
    intro c hc
    obtain ⟨hc₁⟩ :=
      (inferInstance : PreservesLimit K
        (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc
    obtain ⟨hc₂⟩ :=
      (_root_.ModuleCat.preservesLimit_restrictScalars
        ((globalSectionsRingHom X).app U).hom
        (K ⋙ SheafOfModules.evaluation
          (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤ _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
        _root_.ModuleCat.{max u v} (globalSectionsRing X)) := by
    exact (constLimAdj (J := (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ) (C :=
      _root_.ModuleCat.{max u v} (globalSectionsRing X))).rightAdjoint_preservesLimits.preservesLimitsOfShape
  letI : PreservesLimitsOfShape (Discrete ℤ) (moduleGlobalSectionsFunctor.{max u v} X) := by
    unfold moduleGlobalSectionsFunctor
    constructor
    intro K
    constructor
    intro c hc
    have hShape : PreservesLimitsOfShape (Discrete ℤ)
        (moduleGlobalSectionsDiagramFunctor.{max u v} X) := inferInstance
    have h₁ : PreservesLimit K (moduleGlobalSectionsDiagramFunctor.{max u v} X) :=
      hShape.preservesLimit (K := K)
    obtain ⟨hc₁⟩ := h₁.preserves hc
    have h₂ : PreservesLimit
        (K ⋙ moduleGlobalSectionsDiagramFunctor.{max u v} X)
        (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) := inferInstance
    obtain ⟨hc₂⟩ := h₂.preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsAdditiveFunctor X) :=
    preservesLimitsOfShape_of_natIso (ModuleSections.globalSectionsForgetIso X)
  exact (Limits.isLimitOfHasProductOfPreservesLimit (moduleGlobalSectionsAdditiveFunctor X)
    (CochainComplex.InternalHom.family F I n)).lift
      (Limits.Fan.mk _ fun p ↦ AddCommGrpCat.ofHom
        { toFun := fun z ↦
            (globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))).symm
              (z.v p (p + n) rfl)
          map_zero' := by simp
          map_add' := by intro x y; simp })

@[reassoc (attr := simp)]
theorem globalSectionsComparisonDegreeInverse_π
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n p : ℤ) :
    globalSectionsComparisonDegreeInverse O F I n ≫
        (moduleGlobalSectionsAdditiveFunctor X).map
          (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p) =
      AddCommGrpCat.ofHom
        { toFun := fun z : _root_.CochainComplex.HomComplex.Cochain F I n ↦
            (globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))).symm
              (z.v p (p + n) rfl)
          map_zero' := by simp
          map_add' := by intro x y; simp } := by
  letI : HasLimitsOfShape (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ
      (_root_.ModuleCat.{max u v} (globalSectionsRing X)) :=
    moduleGlobalSectionsHasLimitsOfShape X
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsDiagramFunctor.{max u v} X) := by
    apply preservesLimitsOfShape_of_evaluation (moduleGlobalSectionsDiagramFunctor.{max u v} X)
      (Discrete ℤ)
    intro U
    change PreservesLimitsOfShape (Discrete ℤ)
      (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U ⋙
        _root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom)
    letI : PreservesLimitsOfShape (Discrete ℤ)
        (_root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom) :=
      ⟨fun {K} ↦ _root_.ModuleCat.preservesLimit_restrictScalars _ K⟩
    constructor
    intro K
    constructor
    intro c hc
    obtain ⟨hc₁⟩ :=
      (inferInstance : PreservesLimit K
        (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc
    obtain ⟨hc₂⟩ :=
      (_root_.ModuleCat.preservesLimit_restrictScalars
        ((globalSectionsRingHom X).app U).hom
        (K ⋙ SheafOfModules.evaluation
          (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤ _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
        _root_.ModuleCat.{max u v} (globalSectionsRing X)) := by
    exact (constLimAdj (J := (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ) (C :=
      _root_.ModuleCat.{max u v} (globalSectionsRing X))).rightAdjoint_preservesLimits.preservesLimitsOfShape
  letI : PreservesLimitsOfShape (Discrete ℤ) (moduleGlobalSectionsFunctor.{max u v} X) := by
    unfold moduleGlobalSectionsFunctor
    constructor
    intro K
    constructor
    intro c hc
    have hShape : PreservesLimitsOfShape (Discrete ℤ)
        (moduleGlobalSectionsDiagramFunctor.{max u v} X) := inferInstance
    have h₁ : PreservesLimit K (moduleGlobalSectionsDiagramFunctor.{max u v} X) :=
      hShape.preservesLimit (K := K)
    obtain ⟨hc₁⟩ := h₁.preserves hc
    have h₂ : PreservesLimit
        (K ⋙ moduleGlobalSectionsDiagramFunctor.{max u v} X)
        (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) := inferInstance
    obtain ⟨hc₂⟩ := h₂.preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsAdditiveFunctor X) :=
    preservesLimitsOfShape_of_natIso (ModuleSections.globalSectionsForgetIso X)
  exact (Limits.isLimitOfHasProductOfPreservesLimit (moduleGlobalSectionsAdditiveFunctor X)
    (CochainComplex.InternalHom.family F I n)).fac _ (Discrete.mk p)

/-- The forward and inverse degree maps are mutually inverse.  The inverse is assembled by the
product universal property and is therefore canonical; the two equalities are named separately
so downstream code can use them without unfolding the product presentation. -/
theorem globalSectionsComparisonDegreeIso_hom_inv_id
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    AddCommGrpCat.ofHom (globalSectionsCochain O F I n) ≫
        globalSectionsComparisonDegreeInverse O F I n = 𝟙 _ := by
  letI : HasLimitsOfShape (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ
      (_root_.ModuleCat.{max u v} (globalSectionsRing X)) :=
    moduleGlobalSectionsHasLimitsOfShape X
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsDiagramFunctor.{max u v} X) := by
    apply preservesLimitsOfShape_of_evaluation (moduleGlobalSectionsDiagramFunctor.{max u v} X)
      (Discrete ℤ)
    intro U
    change PreservesLimitsOfShape (Discrete ℤ)
      (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U ⋙
        _root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom)
    letI : PreservesLimitsOfShape (Discrete ℤ)
        (_root_.ModuleCat.restrictScalars ((globalSectionsRingHom X).app U).hom) :=
      ⟨fun {K} ↦ _root_.ModuleCat.preservesLimit_restrictScalars _ K⟩
    constructor
    intro K
    constructor
    intro c hc
    obtain ⟨hc₁⟩ :=
      (inferInstance : PreservesLimit K
        (SheafOfModules.evaluation (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc
    obtain ⟨hc₂⟩ :=
      (_root_.ModuleCat.preservesLimit_restrictScalars
        ((globalSectionsRingHom X).app U).hom
        (K ⋙ SheafOfModules.evaluation
          (SheafOfModules.RingedSite.ringSheaf J O) U)).preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤ _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
        _root_.ModuleCat.{max u v} (globalSectionsRing X)) := by
    exact (constLimAdj (J := (RingedSite.ofCommRingSheaf J O).carrierᵒᵖ) (C :=
      _root_.ModuleCat.{max u v} (globalSectionsRing X))).rightAdjoint_preservesLimits.preservesLimitsOfShape
  letI : PreservesLimitsOfShape (Discrete ℤ) (moduleGlobalSectionsFunctor.{max u v} X) := by
    unfold moduleGlobalSectionsFunctor
    constructor
    intro K
    constructor
    intro c hc
    have hShape : PreservesLimitsOfShape (Discrete ℤ)
        (moduleGlobalSectionsDiagramFunctor.{max u v} X) := inferInstance
    have h₁ : PreservesLimit K (moduleGlobalSectionsDiagramFunctor.{max u v} X) :=
      hShape.preservesLimit (K := K)
    obtain ⟨hc₁⟩ := h₁.preserves hc
    have h₂ : PreservesLimit
        (K ⋙ moduleGlobalSectionsDiagramFunctor.{max u v} X)
        (lim : ((RingedSite.ofCommRingSheaf J O).carrierᵒᵖ ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) ⥤
          _root_.ModuleCat.{max u v} (globalSectionsRing X)) := inferInstance
    obtain ⟨hc₂⟩ := h₂.preserves hc₁
    exact ⟨hc₂⟩
  letI : PreservesLimitsOfShape (Discrete ℤ)
      (moduleGlobalSectionsAdditiveFunctor X) :=
    preservesLimitsOfShape_of_natIso (ModuleSections.globalSectionsForgetIso X)
  apply (Limits.isLimitOfHasProductOfPreservesLimit (moduleGlobalSectionsAdditiveFunctor X)
    (CochainComplex.InternalHom.family F I n)).hom_ext
  intro p
  rcases p with ⟨p⟩
  change (AddCommGrpCat.ofHom (globalSectionsCochain O F I n) ≫
    globalSectionsComparisonDegreeInverse O F I n) ≫
      (moduleGlobalSectionsAdditiveFunctor X).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p) = _
  rw [Category.assoc, globalSectionsComparisonDegreeInverse_π]
  ext z
  change (globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))).symm
    (globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))
      (((moduleGlobalSectionsAdditiveFunctor X).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom z) ≫
      eqToHom (congrArg I.X rfl)) = _
  simp <;> rfl

theorem globalSectionsComparisonDegreeIso_inv_hom_id
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    globalSectionsComparisonDegreeInverse O F I n ≫
        AddCommGrpCat.ofHom (globalSectionsCochain O F I n) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro z
  apply _root_.CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  subst q
  change globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))
      (((moduleGlobalSectionsAdditiveFunctor X).map
        (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom
        ((globalSectionsComparisonDegreeInverse O F I n).hom z)) ≫ eqToHom _ = _
  have h := ConcreteCategory.congr_hom
    (globalSectionsComparisonDegreeInverse_π O F I n p) z
  change (((moduleGlobalSectionsAdditiveFunctor X).map
    (Limits.Pi.π (CochainComplex.InternalHom.family F I n) p)).hom
      ((globalSectionsComparisonDegreeInverse O F I n).hom z)) =
    (globalSectionsHomAddEquiv O (F.X p) (I.X (p + n))).symm
      (z.v p (p + n) rfl) at h
  rw [h]
  simp <;> rfl

/-- Degreewise additive-group isomorphism from actual global sections to the Hom complex. -/
def globalSectionsComparisonDegreeIso
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n : ℤ) :
    (globalSectionsComplex O F I).X n ≅
      (_root_.CochainComplex.HomComplex F I).X n :=
  { hom := AddCommGrpCat.ofHom (globalSectionsCochain O F I n)
    inv := globalSectionsComparisonDegreeInverse O F I n
    hom_inv_id := globalSectionsComparisonDegreeIso_hom_inv_id O F I n
    inv_hom_id := globalSectionsComparisonDegreeIso_inv_hom_id O F I n }

/-- The degreewise section equivalences commute with the graded-commutator differential.
The two summands are respectively postcomposition by the target differential and signed
precomposition by the source differential. -/
theorem globalSectionsComparisonDegreeIso_comm
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (n m : ℤ) (h : n + 1 = m) :
    (globalSectionsComparisonDegreeIso O F I n).hom ≫
        (_root_.CochainComplex.HomComplex F I).d n m =
      (globalSectionsComplex O F I).d n m ≫
        (globalSectionsComparisonDegreeIso O F I m).hom := by
  sorry

/-- The actual chain comparison from global sections of the sheaf-Hom complex to the global
Hom complex. -/
def globalSectionsComparison
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    globalSectionsComplex O F I ⟶
      _root_.CochainComplex.HomComplex F I where
  f n := (globalSectionsComparisonDegreeIso O F I n).hom
  comm' n m h := globalSectionsComparisonDegreeIso_comm O F I n m h

/-- The degreewise equivalences assemble to an isomorphism of cochain complexes. -/
def globalSectionsComparisonIso
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    globalSectionsComplex O F I ≅
      _root_.CochainComplex.HomComplex F I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ globalSectionsComparisonDegreeIso O F I n)
    (fun n m h ↦ globalSectionsComparisonDegreeIso_comm O F I n m h)

/-- Global sections of the sheaf-Hom map induced by precomposition. -/
def globalSectionsModelPre
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    {P F : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    globalSectionsComplex O F I ⟶ globalSectionsComplex O P I :=
  ((moduleGlobalSectionsAdditiveFunctor X).mapHomologicalComplex (.up ℤ)).map
    (InternalHom.modelPre a I)

/-- Global sections of the sheaf-Hom map induced by postcomposition. -/
def globalSectionsModelPost
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I K : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (g : I ⟶ K) :
    globalSectionsComplex O F I ⟶ globalSectionsComplex O F K :=
  ((moduleGlobalSectionsAdditiveFunctor X).mapHomologicalComplex (.up ℤ)).map
    ((InternalHom.strictInternalHom.obj (Opposite.op F)).map g)

/-- The global section comparison intertwines source precomposition with the Hom-complex
precomposition map. -/
theorem globalSectionsComparison_precomp
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    {P F : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ}
    (a : P ⟶ F) (I : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ) :
    globalSectionsModelPre O a I ≫ globalSectionsComparison O P I =
      globalSectionsComparison O F I ≫
        CategoryTheory.CochainComplex.homComplexPrecomp (f := a) (I := I) := by
  sorry

/-- The global section comparison intertwines target postcomposition with the Hom-complex
postcomposition map. -/
theorem globalSectionsComparison_postcomp
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    (F I K : CochainComplex (SheafOfModules.RingedSite.ringedSiteModuleCategory J O) ℤ)
    (g : I ⟶ K) :
    globalSectionsModelPost O F I K g ≫ globalSectionsComparison O F K =
      globalSectionsComparison O F I ≫
        CategoryTheory.CochainComplex.homComplexPostcomp (N := F) g := by
  sorry

end GlobalModel

/-- Lemma 21.35.1 (08JA), global form: global degree-zero cohomology of the derived internal Hom
computes morphisms in `D(O_X)`. The object is the actual K-injective sheaf RHom,
as constructed immediately before Stacks 08JA. -/
@[stacks 08JA "global derived internal-Hom cohomology"]
theorem globalH0_isomorphic_derivedHom
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
    [Functor.HasRightDerivedFunctor
      (moduleGlobalSectionsToDerived.{max u v} X) (ModuleQis.{max u v} X)]
    [IsGrothendieckAbelian (ModuleCat.{max u v} X)]
    (L M : ModuleDerived.{max u v} X) :
    IsIsomorphic
      (AddCommGrpCat.uliftFunctor.{(max u v) + 1, max u v}.obj
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} (0 : ℤ)).obj
          ((RΓ[X]).obj (InternalHom.obj (J := J) (O := O) L M))))
      (AddCommGrpCat.of (L ⟶ M)) := sorry

end RingedSite.Hom.ModuleDerived.InternalHom.Cohomology
