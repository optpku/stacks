module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.RingedComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TopCat

universe u

namespace AlgebraicGeometry.Scheme

/-- Pushforward along the canonical comparison from the small Zariski ringed site of a scheme
to the ringed site of its open subsets is an equivalence of module categories. -/
instance smallZariskiModulePushforward_isEquivalence (S : Scheme.{u}) :
    (smallZariskiRingedSiteHom S).modulePushforward.{u}.IsEquivalence := by
  exact RingedSite.Hom.modulePushforward_isEquivalence
    (smallZariskiRingedSiteHom S)

/-- Evaluate a small-Zariski module on the open subschemes `U → S` and
restrict scalars by the specified global-sections comparison. -/
noncomputable def smallZariskiOpensModules (S : Scheme.{u}) :
    SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S) ⥤ S.Modules :=
  @SheafOfModules.pushforward _ _ _ _
    (Opens.grothendieckTopology (S : TopCat))
    (SmallStandardTopology.topology .zariski S)
    (smallZariskiOpenFunctor S) S.ringCatSheaf
    (AssociatedModule.smallStructureSheaf .zariski S)
    (smallZariskiOpenFunctor_isContinuous S) (smallZariskiOpensStructureMap S)

/-- Evaluation on an open uses the original module at its open subscheme. -/
theorem smallZariskiOpensModules_obj (S : Scheme.{u})
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (U : S.Opensᵒᵖ) :
    ((smallZariskiOpensModules S).obj M).val.obj U =
      (ModuleCat.restrictScalars
        ((smallZariskiOpensStructureMap S).hom.app U).hom).obj
          (M.val.obj ((smallZariskiOpenFunctor S).op.obj U)) := rfl

/-- Restriction is the original restriction map, on underlying elements. -/
theorem smallZariskiOpensModules_restrict (S : Scheme.{u})
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    {U V : S.Opensᵒᵖ} (i : U ⟶ V)
    (x : ((smallZariskiOpensModules S).obj M).val.obj U) :
    ((smallZariskiOpensModules S).obj M).val.map i x =
      M.val.map ((smallZariskiOpenFunctor S).op.map i) x := rfl

/-- Morphisms are evaluated component by component on open subschemes. -/
theorem smallZariskiOpensModules_map (S : Scheme.{u})
    {M N : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)}
    (f : M ⟶ N) (U : S.Opensᵒᵖ) :
    ((smallZariskiOpensModules S).map f).val.app U =
      (ModuleCat.restrictScalars
        ((smallZariskiOpensStructureMap S).hom.app U).hom).map
          (f.val.app ((smallZariskiOpenFunctor S).op.obj U)) := rfl

/-- Forgetting module scalars commutes with the specified opens evaluation. -/
noncomputable def smallZariskiOpensModulesUnderlyingIso (S : Scheme.{u}) :
    smallZariskiOpensModules S ⋙ SheafOfModules.toSheaf S.ringCatSheaf ≅
      SheafOfModules.toSheaf (AssociatedModule.smallStructureSheaf .zariski S) ⋙
        smallZariskiAdditivePushforward S :=
  Iso.refl _

section Cohomology

set_option backward.isDefEq.respectTransparency false

variable (S : Scheme.{u})

/-- The additive coefficient sheaf, pinned to the native small-Zariski topology. -/
noncomputable abbrev smallZariskiModuleAdditiveSheaf
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) :
    Sheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf _).obj M

/-- The actual small-site to opens map on ordinary `H'`, induced by exact
open-subscheme evaluation and its specified universal section. -/
noncomputable def smallZariskiCohomologyRestriction
    (F : Sheaf S.smallZariskiTopology AddCommGrpCat.{u}) (U : S.Opens) (q : ℕ) :
    F.H' q ((smallZariskiOpenFunctor S).obj U) ⟶
      ((smallZariskiAdditivePushforward S).obj F).H' q U :=
  Sheaf.Cohomology.mapOfExactPullback
    (smallZariskiAdditivePushforward S) (smallZariskiCohomologyGenerator S U)
    ((smallZariskiAdditivePushforward S).obj F) (𝟙 _) q

/-- The restriction comparison is natural in every additive coefficient sheaf. -/
noncomputable def smallZariskiCohomologyRestrictionNatTrans (U : S.Opens) (q : ℕ) :
    Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj U) q ⟶
      smallZariskiAdditivePushforward S ⋙
        Sheaf.cohomologyAtObjectFunctor (Opens.grothendieckTopology (S : TopCat)) U q where
  app F := smallZariskiCohomologyRestriction S F U q
  naturality _ _ f :=
    Sheaf.Cohomology.mapOfExactPullback_naturality
      (smallZariskiAdditivePushforward S) (smallZariskiCohomologyGenerator S U)
      f ((smallZariskiAdditivePushforward S).map f) (𝟙 _) (𝟙 _) (by simp) q

/-- In degree zero, restriction is exactly evaluation of the original section
on its open subscheme. -/
theorem smallZariskiCohomologyRestriction_zero
    (F : Sheaf S.smallZariskiTopology AddCommGrpCat.{u}) (U : S.Opens)
    (x : F.H' 0 ((smallZariskiOpenFunctor S).obj U)) :
    Sheaf.cohomologyZeroEquivSections (Opens.grothendieckTopology (S : TopCat))
        ((smallZariskiAdditivePushforward S).obj F) U
        (smallZariskiCohomologyRestriction S F U 0 x) =
      Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology F
        ((smallZariskiOpenFunctor S).obj U) x := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective _ F).surjective x
  calc
    _ = Sheaf.cohomologyZeroEquivSections (Opens.grothendieckTopology (S : TopCat))
        ((smallZariskiAdditivePushforward S).obj F) U
        (Abelian.Ext.mk₀ (smallZariskiCohomologyGenerator S U ≫
          (smallZariskiAdditivePushforward S).map f ≫ 𝟙 _)) :=
      congrArg (Sheaf.cohomologyZeroEquivSections
        (Opens.grothendieckTopology (S : TopCat))
        ((smallZariskiAdditivePushforward S).obj F) U)
        (Sheaf.Cohomology.mapOfExactPullback_mk₀
          (smallZariskiAdditivePushforward S) (smallZariskiCohomologyGenerator S U)
          ((smallZariskiAdditivePushforward S).obj F) (𝟙 _) f)
    _ = _ := by
      change GrothendieckTopology.FreeAbelianYoneda.homEquiv _ U _
          (Abelian.Ext.homEquiv₀ (Abelian.Ext.homEquiv₀.symm
            (smallZariskiCohomologyGenerator S U ≫
              (smallZariskiAdditivePushforward S).map f ≫ 𝟙 _))) =
        GrothendieckTopology.FreeAbelianYoneda.homEquiv _
          ((smallZariskiOpenFunctor S).obj U) F
          (Abelian.Ext.homEquiv₀ (Abelian.Ext.homEquiv₀.symm f))
      simp only [Equiv.apply_symm_apply, Category.comp_id]
      exact smallZariskiCohomologyGenerator_comp S U F f

/-- Exact equivalence of the sites makes this particular restriction map
invertible. Any inverse used below is the unique inverse of this specified map. -/
theorem smallZariskiCohomologyRestriction_isIso (U : S.Opens) (q : ℕ) :
    IsIso (smallZariskiCohomologyRestrictionNatTrans S U q) := by
  letI : ∀ F, IsIso ((smallZariskiCohomologyRestrictionNatTrans S U q).app F) :=
    fun F ↦ Sheaf.Cohomology.mapOfExactPullback_isIso
      (smallZariskiAdditivePushforward S) (smallZariskiCohomologyGenerator S U)
      ((smallZariskiAdditivePushforward S).obj F) (𝟙 _) q
  exact NatIso.isIso_of_isIso_app _

/-- Scheme-module cohomology to small-Zariski `H'`, natural in the small-site
module. The first factor is the existing resolution-to-Ext comparison. The last
factor is the unique inverse of the explicitly constructed restriction map. No
isomorphism is selected from a `Nonempty` assertion. -/
noncomputable def smallZariskiCohomologyComparison (q : ℕ) :
    smallZariskiOpensModules S ⋙ Scheme.Modules.cohomologyFunctor S q ⋙
        forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u} ⟶
      SheafOfModules.toSheaf (AssociatedModule.smallStructureSheaf .zariski S) ⋙
        Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q := by
  exact
    Functor.whiskerLeft (smallZariskiOpensModules S)
      (RingedSpace.moduleCohomologyAtOpenForgetComparison (X := S.toRingedSpace) ⊤ q) ≫
    (Functor.associator (smallZariskiOpensModules S)
      (SheafOfModules.toSheaf S.ringCatSheaf)
      (Sheaf.cohomologyAtObjectFunctor
        (Opens.grothendieckTopology (S : TopCat)) ⊤ q)).inv ≫
    Functor.whiskerRight (smallZariskiOpensModulesUnderlyingIso S).hom
      (Sheaf.cohomologyAtObjectFunctor
        (Opens.grothendieckTopology (S : TopCat)) ⊤ q) ≫
    (Functor.associator (SheafOfModules.toSheaf
      (AssociatedModule.smallStructureSheaf .zariski S))
      (smallZariskiAdditivePushforward S)
      (Sheaf.cohomologyAtObjectFunctor
        (Opens.grothendieckTopology (S : TopCat)) ⊤ q)).hom ≫
    Functor.whiskerLeft
      (SheafOfModules.toSheaf (AssociatedModule.smallStructureSheaf .zariski S))
      (@CategoryTheory.inv _ _ _ _ (smallZariskiCohomologyRestrictionNatTrans S ⊤ q)
        (smallZariskiCohomologyRestriction_isIso S ⊤ q))

/-- Coefficient naturality of the specified scheme/small-site comparison. -/
theorem smallZariskiCohomologyComparison_naturality
    {M N : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)}
    (f : M ⟶ N) (q : ℕ) :
    (forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).map
        ((Scheme.Modules.cohomologyFunctor S q).map ((smallZariskiOpensModules S).map f)) ≫
        (smallZariskiCohomologyComparison S q).app N =
      (smallZariskiCohomologyComparison S q).app M ≫
        (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q).map
            ((SheafOfModules.toSheaf _).map f) :=
  (smallZariskiCohomologyComparison S q).naturality f

/-- In degree zero, the comparison sends the canonical cohomology class of a
section to that same section at the top open subscheme. -/
theorem smallZariskiCohomologyComparison_zero
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (x : ((smallZariskiOpensModules S).obj M).val.obj (op ⊤)) :
    Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology
      ((SheafOfModules.toSheaf _).obj M) ((smallZariskiOpenFunctor S).obj ⊤)
      ((smallZariskiCohomologyComparison S 0).app M
        (((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app
          ((smallZariskiOpensModules S).obj M)).hom x)) = x := sorry

/-- The comparison is an isomorphism for all small-Zariski modules; no
quasi-coherence hypothesis is required for a change of presentation. -/
theorem smallZariskiCohomologyComparison_isIso (q : ℕ) :
    IsIso (smallZariskiCohomologyComparison S q) := by
  letI := smallZariskiCohomologyRestriction_isIso S ⊤ q
  letI := RingedSpace.moduleCohomologyAtOpenForgetComparison_isIso
    (X := S.toRingedSpace) ⊤ q
  unfold smallZariskiCohomologyComparison
  infer_instance

/-- Pull back a global function along the structural morphism of a small-site
object. This is the standard global-section scalar, before taking cohomology. -/
def smallZariskiGlobalFunction (a : Γ(S, ⊤)) (U : S.smallZariskiSiteᵒᵖ) :
    (AssociatedModule.smallStructureSheaf .zariski S).obj.obj U :=
  U.unop.hom.appTop.hom a

/-- Pullback of a global function commutes with every small-site restriction. -/
theorem smallZariskiGlobalFunction_naturality (a : Γ(S, ⊤))
    {U V : S.smallZariskiSiteᵒᵖ} (i : U ⟶ V) :
    (AssociatedModule.smallStructureSheaf .zariski S).obj.map i
        (smallZariskiGlobalFunction S a U) = smallZariskiGlobalFunction S a V := by
  change ((smallZariskiForget S).map i.unop).left.appTop.hom
    (U.unop.hom.appTop.hom a) = V.unop.hom.appTop.hom a
  exact congrArg (fun f : V.unop.left ⟶ S ↦ f.appTop.hom a)
    (Over.w ((smallZariskiForget S).map i.unop))

/-- The original section-module action, with the scalar and module
presentations explicit after forgetting to an additive sheaf. -/
noncomputable def smallZariskiSectionSMul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (U : S.smallZariskiSiteᵒᵖ) (a : Γ(S, ⊤))
    (x : (smallZariskiModuleAdditiveSheaf S M).obj.obj U) :
    (smallZariskiModuleAdditiveSheaf S M).obj.obj U :=
  @SMul.smul ((AssociatedModule.smallStructureSheaf .zariski S).obj.obj U)
    (M.val.obj U) (ModuleCat.isModule (M.val.obj U)).toSMul
    (smallZariskiGlobalFunction S a U) x

/-- Multiplication on the additive coefficient sheaf by the pullback of a
global function. Its components are explicitly `x ↦ a|_U • x`. -/
noncomputable def smallZariskiCoefficientMul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) (a : Γ(S, ⊤)) :
    smallZariskiModuleAdditiveSheaf S M ⟶ smallZariskiModuleAdditiveSheaf S M :=
  ⟨{
    app := fun U ↦ AddCommGrpCat.ofHom
      (AddMonoidHom.mk' (smallZariskiSectionSMul S M U a)
        (fun x y ↦ smul_add (smallZariskiGlobalFunction S a U)
          (show M.val.obj U from x) (show M.val.obj U from y)))
    naturality := fun {U V} i ↦ by
      ext x
      change smallZariskiGlobalFunction S a V •
          (show M.val.obj V from (M.val.map i).hom x) =
        (M.val.map i).hom
          (smallZariskiGlobalFunction S a U • (show M.val.obj U from x))
      simpa only [smallZariskiGlobalFunction_naturality] using
        (M.val.map_smul i (smallZariskiGlobalFunction S a U)
          (show M.val.obj U from x)).symm }⟩

@[simp]
theorem smallZariskiCoefficientMul_app
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (a : Γ(S, ⊤)) (U : S.smallZariskiSiteᵒᵖ) (x : M.val.obj U) :
    (smallZariskiCoefficientMul S M a).hom.app U x =
      @SMul.smul ((AssociatedModule.smallStructureSheaf .zariski S).obj.obj U)
        (M.val.obj U) (ModuleCat.isModule (M.val.obj U)).toSMul
        (smallZariskiGlobalFunction S a U) x := rfl

@[simp]
theorem smallZariskiCoefficientMul_one
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) :
    smallZariskiCoefficientMul S M 1 = 𝟙 _ := by
  ext U x
  change smallZariskiGlobalFunction S 1 U • (show M.val.obj U from x) = x
  have h : smallZariskiGlobalFunction S 1 U = 1 := U.unop.hom.appTop.hom.map_one
  rw [h, one_smul]

theorem smallZariskiCoefficientMul_mul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (a b : Γ(S, ⊤)) :
    smallZariskiCoefficientMul S M (a * b) =
      smallZariskiCoefficientMul S M b ≫ smallZariskiCoefficientMul S M a := by
  ext U x
  change smallZariskiGlobalFunction S (a * b) U • (show M.val.obj U from x) =
    smallZariskiGlobalFunction S a U •
      (smallZariskiGlobalFunction S b U • (show M.val.obj U from x))
  have h : smallZariskiGlobalFunction S (a * b) U =
      smallZariskiGlobalFunction S a U * smallZariskiGlobalFunction S b U :=
    U.unop.hom.appTop.hom.map_mul a b
  rw [h, mul_smul]

theorem smallZariskiCoefficientMul_add
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (a b : Γ(S, ⊤)) :
    smallZariskiCoefficientMul S M (a + b) =
      smallZariskiCoefficientMul S M a + smallZariskiCoefficientMul S M b := by
  ext U x
  change smallZariskiGlobalFunction S (a + b) U • (show M.val.obj U from x) =
    smallZariskiGlobalFunction S a U • (show M.val.obj U from x) +
      smallZariskiGlobalFunction S b U • (show M.val.obj U from x)
  have h : smallZariskiGlobalFunction S (a + b) U =
      smallZariskiGlobalFunction S a U + smallZariskiGlobalFunction S b U :=
    U.unop.hom.appTop.hom.map_add a b
  rw [h, add_smul]

@[simp]
theorem smallZariskiCoefficientMul_zero
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) :
    smallZariskiCoefficientMul S M 0 = 0 := by
  ext U x
  change smallZariskiGlobalFunction S 0 U • (show M.val.obj U from x) = 0
  have h : smallZariskiGlobalFunction S 0 U = 0 := U.unop.hom.appTop.hom.map_zero
  rw [h, zero_smul]

/-- The standard `Γ(S, ⊤)`-module structure on small-site `H'`: apply cohomology
to multiplication by the pullback of the global function on the coefficient.
The action is constructed directly, without transporting it along the comparison. -/
noncomputable instance smallZariskiCohomologyModule
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) (q : ℕ) :
    Module Γ(S, ⊤)
      ((smallZariskiModuleAdditiveSheaf S M).H' q ((smallZariskiOpenFunctor S).obj ⊤)) where
  smul a := (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
    ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a)
  one_smul x := by
    change (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M 1) x = x
    have h : (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M 1) =
        𝟙 _ := by
      rw [smallZariskiCoefficientMul_one, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom h x
  mul_smul a b x := by
    change (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M (a * b)) x =
      ((Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a))
          ((Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
            ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M b) x)
    have h : (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M (a * b)) =
        (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M b) ≫
        (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a) := by
      rw [smallZariskiCoefficientMul_mul, CategoryTheory.Functor.map_comp]
    exact ConcreteCategory.congr_hom h x
  smul_zero a := ((Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
    ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a)).hom.map_zero
  smul_add a x y := ((Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
    ((smallZariskiOpenFunctor S).obj ⊤) q).map
      (smallZariskiCoefficientMul S M a)).hom.map_add x y
  add_smul a b x := by
    change (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M (a + b)) x = _
    have h : (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M (a + b)) =
        (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a) +
        (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
          ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M b) := by
      rw [smallZariskiCoefficientMul_add, CategoryTheory.Functor.map_add]
    exact ConcreteCategory.congr_hom h x
  zero_smul x := by
    change (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M 0) x = 0
    have h : (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
        ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M 0) = 0 := by
      rw [smallZariskiCoefficientMul_zero, CategoryTheory.Functor.map_zero]
    exact ConcreteCategory.congr_hom h x

/-- Public computation rule for the standard scalar action in every degree. -/
theorem smallZariskiCohomology_smul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) (q : ℕ)
    (a : Γ(S, ⊤))
    (x : (smallZariskiModuleAdditiveSheaf S M).H' q ((smallZariskiOpenFunctor S).obj ⊤)) :
    a • x = (Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q).map (smallZariskiCoefficientMul S M a) x := rfl

/-- In degree zero the scalar action is ordinary multiplication on sections. -/
theorem smallZariskiCohomologyZero_smul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S))
    (a : Γ(S, ⊤))
    (x : (smallZariskiModuleAdditiveSheaf S M).H' 0 ((smallZariskiOpenFunctor S).obj ⊤)) :
    Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology
        ((SheafOfModules.toSheaf _).obj M) ((smallZariskiOpenFunctor S).obj ⊤) (a • x) =
      smallZariskiSectionSMul S M (op ((smallZariskiOpenFunctor S).obj ⊤)) a
        (Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology
          ((SheafOfModules.toSheaf _).obj M) ((smallZariskiOpenFunctor S).obj ⊤) x) :=
  Sheaf.cohomologyZeroEquivSections_naturality S.smallZariskiTopology
    (smallZariskiCoefficientMul S M a) ((smallZariskiOpenFunctor S).obj ⊤) x

/-- The specified comparison is linear for the native scheme-cohomology action
and the coefficient-multiplication action on small-site `H'`. -/
theorem smallZariskiCohomologyComparison_smul
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) (q : ℕ)
    (a : Γ(S, ⊤)) (x : Scheme.Modules.cohomology ((smallZariskiOpensModules S).obj M) q) :
    (smallZariskiCohomologyComparison S q).app M (a • x) =
      a • (show (smallZariskiModuleAdditiveSheaf S M).H' q
        ((smallZariskiOpenFunctor S).obj ⊤) from
          (smallZariskiCohomologyComparison S q).app M x) := sorry

/-- The comparison bundled over the standard global section ring. -/
noncomputable def smallZariskiCohomologyLinearComparison
    (M : SheafOfModules (AssociatedModule.smallStructureSheaf .zariski S)) (q : ℕ) :
    Scheme.Modules.cohomology ((smallZariskiOpensModules S).obj M) q →ₗ[Γ(S, ⊤)]
      (smallZariskiModuleAdditiveSheaf S M).H' q ((smallZariskiOpenFunctor S).obj ⊤) where
  toFun := fun x ↦ (smallZariskiCohomologyComparison S q).app M x
  map_add' := ((smallZariskiCohomologyComparison S q).app M).hom.map_add
  map_smul' := smallZariskiCohomologyComparison_smul S M q

end Cohomology

end AlgebraicGeometry.Scheme
